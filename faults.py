"""Independent tests on a completed build. Originals must pass. Mutants must fail for the right reason."""
import argparse,sys,os,re,subprocess,pathlib,importlib.util,json,hashlib,datetime
P=pathlib.Path
def require(value, reason):
    if not value:raise RuntimeError(reason)
def tick(*xs):print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='milliseconds'),*xs,flush=True)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=P,required=True)
    ap.add_argument('--build',type=P,required=True)
    ap.add_argument('--out',type=P,required=True)
    ap.add_argument('--cpu',type=int)
    a=ap.parse_args()
    if hasattr(os,'sched_getaffinity'):
        allowed=os.sched_getaffinity(0)
        cpu=a.cpu if a.cpu is not None else min(allowed)
        require(cpu in allowed,'invalid requested affinity')
        os.sched_setaffinity(0,{cpu})
    os.umask(0o077);out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
    target=a.build.resolve(strict=True)
    src=target/'src'
    spec=importlib.util.spec_from_file_location('verification52',src/'verify.py')
    verifier=importlib.util.module_from_spec(spec);spec.loader.exec_module(verifier)
    expected=verifier.audit_source(src)
    raw=(target/'Audit.build.log').read_text()
    require(verifier.check_report(raw,expected)==len(expected),'positive audit failed')
    name=next(x for x in raw.splitlines() if x.startswith("'Cat52.answer' depends on axioms:"))
    bad=[('duplicate',raw+'\n'+name+'\n'),('omitted',raw.replace(name,'')),
         ('wrong-name',raw.replace(name,name.replace('Cat52.answer','Cat52.notAnswer'))),
         ('truncated',raw[:raw.index(name)+10]),
         ('forbidden-axiom',raw.replace(name,name.replace('Quot.sound','\n sorryAx')))]
    for label,x in bad:
        try: verifier.check_report(x,expected)
        except RuntimeError as err:tick('EXPECTED rejection',label,str(err));continue
        raise RuntimeError('accepted '+label)
    libs=[str(target/'objects')]
    for pkg in json.loads((src/'lake-manifest.json').read_text())['packages']:
        lib=a.packages.resolve()/pkg['name']/'.lake/build/lib/lean'
        if lib.is_dir():libs.append(str(lib))
    env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':os.pathsep.join(libs),'TMPDIR':str(out)}
    pairs=[
        ('upper', 'Band 1 3 1 4','Band 1 2 1 4'),
        ('lower', 'Band 3 5 1 4','Band 4 5 1 4'),
        ('clique-translation','¬ Band 4 8 9 (17 + 1)','¬ Band 4 8 9 (16 + 1)'),
        ('path-translation','¬ Band 1 3 4 8','¬ Band 1 3 4 7'),
        ('repeated', 'Band 0 0 2 2','Band 1 1 2 2'),
        ('outer-edge','Band 5 15 (five 2) (five 3)','¬ Band 5 15 (five 2) (five 3)'),
    ]
    extra='''
example : (DiffAt (⊤ : SimpleGraph (Fin 4)) 1 3 ∧ DiffAt (cycleGraph 6) 3 5) ∧
    ¬ Difference (exampleGraph 6) := ⟨⟨four_positive, six_positive⟩, six_joint_negative⟩
example : TreeAt true (⊤ : SimpleGraph (Fin 2)) 1 1 ∧
    ¬ TreeAt false (⊤ : SimpleGraph (Fin 2)) 1 1 := ⟨one_edge_allowed, one_edge_excluded⟩
example : DiffAt (⊥ : SimpleGraph Unit) 3 5 ∧ ¬ Literal true (⊥ : SimpleGraph Unit) :=
  singleton_control true 3 5 (by decide)
'''
    for badcase in (False,True):
        code='import Cat52\nopen Cat52 SimpleGraph\n'
        for label,pos,neg in pairs:
            code+='example : '+(neg if badcase else pos)+' := by unfold Band gap; decide\n'
        if not badcase:code+=extra
        key='Mutated' if badcase else 'Original'
        f=out/(key+'.lean');f.write_text(code)
        p=subprocess.run(['lean','-j1','-DwarningAsError=true',f.name],cwd=out,env=env,
                         text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(key+'.log')).write_text(p.stdout)
        errors=[int(t) for t in re.findall(r'^'+key+r'\.lean:(\d+):\d+: error',p.stdout,re.M)]
        tick(key,'exit',p.returncode,'errors at',errors,'input SHA256',hashlib.sha256(code.encode()).hexdigest())
        if badcase:
            require(p.returncode==1 and errors==list(range(3,3+len(pairs))) and
                p.stdout.count('decide')>=len(pairs),'wrong reason or missed mutant')
        else:require(p.returncode==0 and not errors,'original failed')
    tick('PASS',len(bad),'report corruptions,',len(pairs),'definition and boundary faults, joint witness and leaf controls')
if __name__=='__main__':main()
