"""Cold-build this project's sources only, using a locked, read-only dependency cache.

Usage: python3 -IB verify.py --packages /absolute/path/to/.lake/packages --out NEW_DIRECTORY
Use the Lean distribution matching lean-toolchain. No Lake update or network access is used.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, platform, re, resource, shutil, subprocess, sys, time

order=['Cat52.'+s for s in ('Definitions','Bound','Deletion','Obstructions','Distance',
       'Construction','Bridge','Answer','Controls')]+['Cat52','Audit']
baseline={'propext','Classical.choice','Quot.sound'}
def require(cond,msg):
    if not cond: raise RuntimeError(msg)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='milliseconds')
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def log(*args):print(now(),*args,flush=True)
def check_report(raw,expected):
    pairs=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",raw,re.M)
    require(len(pairs)==len(expected)==len(set(expected)) and {x for x,_ in pairs}==set(expected),
            'missing, truncated, unexpected or duplicate declaration in axiom report')
    for name,values in pairs:
        axioms={x.strip() for x in values.split(',') if x.strip()}
        require(axioms<=baseline, f'{name} unexpected axioms {axioms-baseline}')
    return len(pairs)
def audit_source(src):
    names=[];theorems=[]
    bad=re.compile(r'(?<!\w)(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|run_tac|ofReduceBool)(?!\w)')
    for module in order:
        path=src/Path(*module.split('.')).with_suffix('.lean')
        text=path.read_text()
        require(not bad.search(text),f'unreviewed construct in {module}')
        ns=[]
        for line in text.splitlines():
            if line.startswith('namespace '):ns.append(line.split()[1])
            elif line.startswith('end '):require(ns.pop()==line.split()[1],'namespace error')
            m=re.match(r'^(theorem|lemma|structure|def|abbrev) ([^ :({]+)',line)
            if m:
                item='.'.join(ns+[m[2]])
                names.append(item)
                if m[1] in ['theorem','lemma']:theorems.append(item)
        require(not ns,'unterminated namespace')
    audit=(src/'Audit.lean').read_text()
    expected=re.findall(r'^#print axioms (\S+)$', audit, re.M)
    require(names==expected,'named declaration audit mismatch')
    require(theorems==re.findall(r'^#check (\S+)$',audit,re.M),'theorem type coverage')
    require(sorted(set(names)-set(theorems))==sorted(re.findall(r'^#print (Cat52\.\S+)$',audit,re.M)),
            'definition audit coverage')
    log('source audit',len(expected),'named declarations,',len(theorems),'theorems')
    return expected
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--cpu',type=int)
    opt=ap.parse_args()
    os.umask(0o077)
    if hasattr(os,'sched_getaffinity'):
        allowed=os.sched_getaffinity(0)
        cpu=opt.cpu if opt.cpu is not None else min(allowed)
        require(cpu in allowed,'CPU is outside inherited affinity')
        os.sched_setaffinity(0,{cpu});log('CPU',sorted(os.sched_getaffinity(0)))
    start=time.monotonic();root=Path(__file__).resolve().parent
    deps=opt.packages.resolve(strict=True)
    dest=opt.out.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    src=dest/'src';obj=dest/'objects';tmp=dest/'tmp'
    for d in (src,obj,tmp):d.mkdir()
    log('host',platform.system(),platform.machine(),platform.release(),sys.version.split()[0])
    pinned=['lean-toolchain','lakefile.toml','lake-manifest.json','verify.py']
    pinned+=[str(Path(*m.split('.')).with_suffix('.lean')) for m in order]
    require(sorted(pinned[4:])==sorted(str(p.relative_to(root)) for p in root.rglob('*.lean')
        if '.lake' not in p.relative_to(root).parts),'unexpected Lean sources')
    originals={}
    for name in pinned:
        f=root/name; g=src/name
        require(f.is_file() and not f.is_symlink(),f'untrusted source path {name}')
        g.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,g)
        require(sha(g)==sha(f),'bad copy')
        originals[name]=sha(g);log('source',originals[name],name)
    expected=audit_source(src)
    env={**os.environ,'LEAN_NUM_THREADS':'1','TMPDIR':str(tmp),'GIT_OPTIONAL_LOCKS':'0',
         'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','LAKE_NO_CACHE':'1'}
    for k in ('LEAN_SRC_PATH','LEAN_PATH','LEAN_ABORT_ON_PANIC','LEAN_SERVER_OPTIONS'):
        env.pop(k,None)
    def run(*argv,file=None):
        t=time.monotonic()
        log('RUN',*map(str,argv))
        p=subprocess.run(argv,env=env,cwd=src,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log('exit',p.returncode,'wall',round(time.monotonic()-t,3))
        if file:(dest/file).write_text(p.stdout)
        if p.returncode:
            print(p.stdout,flush=True);raise RuntimeError(f'failed {argv[0]}')
        return p.stdout
    version=run('lean','--version').strip()
    log(version);log(run('lake','--version').strip())
    require('version '+(src/'lean-toolchain').read_text().strip().split(':v')[-1]+',' in version,
            'toolchain mismatch')
    packages=json.loads((src/'lake-manifest.json').read_text())['packages']
    libs=[]
    for pkg in packages:
        path=deps/pkg['name']
        require(path.is_dir() and pkg['type']=='git','missing locked repository')
        rev=run('git','--no-optional-locks','-C',path,'rev-parse','HEAD').strip()
        status=run('git','--no-optional-locks','-C',path,'status','--porcelain','--untracked-files=no')
        require(rev==pkg['rev'] and not status.strip(),f'checkout mismatch {path.name}')
        log('dependency',path.name,rev)
        lib=path/'.lake/build/lib/lean'
        if lib.is_dir():libs.append(str(lib))
    require(not list(obj.rglob('*.olean')),'nonempty output directory')
    env['LEAN_PATH']=os.pathsep.join([str(obj)]+libs)
    log('project objects initially empty, prebuilt dependency libraries',len(libs))
    for name in order:
        rel=Path(*name.split('.'));of=obj/rel.with_suffix('.olean');of.parent.mkdir(parents=True,exist_ok=True)
        s=run('lean','-j1','-DwarningAsError=true','-o',of,rel.with_suffix('.lean'),file=name+'.build.log')
        require(of.is_file(),f'missing object for {name}')
        if name=='Audit':
            count=check_report(s,expected)
            log('PASS axiom dependency check',count,'allowed',sorted(baseline))
    for name in order:
        # leanchecker matches prefixes. For a parent module replay exactly one file.
        if any(other.startswith(name+'.') for other in order):
            require(re.fullmatch('[A-Za-z0-9.]+',name),'module name')
            helper=src/'ExactReplay.lean'
            helper.write_text('import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n'
                +'  replayFromImports `'+name+'\n  IO.println "replaying '+name+'"\n')
            s=run('lean','-j1','-DwarningAsError=true',helper.name,file=name+'.replay.log')
        else:
            s=run('leanchecker','--verbose',name,file=name+'.replay.log')
        require(s.strip()=='replaying '+name,'unexpected replay list '+s[:300])
        log('PASS',s.strip())
    for name,h in originals.items():
        require(sha(root/name)==sha(src/name)==h,'source drift '+name)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    log('elapsed_s',round(time.monotonic()-start,3),'child_user_s',round(usage.ru_utime,3),
        'child_system_s',round(usage.ru_stime,3),'peak_child_RSS_KiB_Linux',usage.ru_maxrss)
    log('PASS clean project build, kernel replay',len(order),'modules including wrapper and audit,',
        len(expected),'declarations')
if __name__=='__main__':main()
