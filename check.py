"""Rebuild, check every report byte, and challenge the validator with semantic faults."""
from pathlib import Path
import argparse, os, subprocess, sys
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--packages',type=Path,required=True)
parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args()
packages=args.packages.resolve(strict=True)
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
if hasattr(os,'sched_getaffinity'):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def run(file,*cmd):
    subprocess.run([sys.executable,'-IB',file,*cmd],cwd=root,check=True)
def same(raw):
    if raw!=(root/'expected.txt').read_bytes():
        raise ValueError('Type, expansion or dependency report differs from frozen text')
run('formal/verify.py','--packages',packages,'--out',out/'cold')
report=(out/'cold/Audit.build.log').read_bytes()
same(report)
for key in [b'def Cat52.gap : ', b'Cat52.cycle_bound ', b'Cat52.verified : ']:
    index=report.index(b': ',report.index(key))+2
    end=report.index(b'\n',index)
    start=report.rfind(b'\n',0,index)+1
    for corrupt in (report[:index]+b'False'+report[end:],report[:start]+report[end+1:],
                    report[:start]+report[start:end+1]+report[start:],report[:index]):
        try: same(corrupt)
        except ValueError: continue
        raise ValueError('Undetected alteration')
print('PASS full report byte comparison and 12 negative controls',flush=True)
run('faults.py','--packages',packages,'--build',out/'cold','--out',out/'negative')
run('orders.py')
run('controls.py')
print('PASS all checks')
