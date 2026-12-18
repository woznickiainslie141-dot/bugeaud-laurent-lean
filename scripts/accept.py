"""Run from any directory. Missing final theorem must make this command fail."""
import os, sys, re, subprocess
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parents[1]
os.environ.setdefault('LEAN_NUM_THREADS','2')
if hasattr(sys.stdout,'reconfigure'): sys.stdout.reconfigure(encoding='utf8')
def run(args,source=None):
    p=subprocess.run(args,input=source,text=True,encoding='utf8',errors='replace',
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=root)
    print(p.stdout,flush=True)
    if p.returncode: sys.exit(p.returncode)
    return p.stdout
fixed='d019ec38567801e0a4101815a375f9e47d0a3945aefcdad575467093f93bcc30'
data=(root/'BLSpectrum/Statement.lean').read_bytes().replace(b'\r\n',b'\n')
if sha256(data).hexdigest()!=fixed:
    sys.exit("The target file differs from the reviewed snapshot. Restore it and prove additional results in new modules.")
run(['lake','build'])
name='BLSpectrum.bugeaud_laurent'
source=f'''import BLSpectrum
set_option pp.universes true in
#check @{name}
example : BLSpectrum.SpectrumProblem := @{name}
#print axioms {name}
'''
log=run(['lake','env','lean','--stdin'],source)
m=re.search(re.escape("'"+name+"' depends on axioms:")+r'\s*\[([^\]]*)\]',log)
if m:
    unexpected=set(s.strip() for s in m[1].split(',') if s.strip())-{'Classical.choice','propext','Quot.sound'}
    if unexpected: sys.exit('Unexpected axioms '+repr(unexpected))
elif "'"+name+"' does not depend on any axioms" not in log:
    sys.exit("No final axiom report found.")
for f in (root/'BLSpectrum.lean',*(root/'BLSpectrum').rglob('*.lean')):
    for n,line in enumerate(f.read_text(encoding='utf8').splitlines(),1):
        if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b',line.split('--')[0]):
            sys.exit(f"Review source token in {f}:{n}")
print("PASS. Frozen interface, root build, imported proof and axiom allow-list checked.")
