"""Recheck the dependency closure exported by the pinned Lean toolchain.

Run after scripts/accept.py. The JSONL file stays local and is not needed for
distribution. All proof data are regenerated from the package.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

project = Path(__file__).resolve().parents[1]
root = project
work = project / '.work'
work.mkdir(exist_ok=True)
theorem = 'BLSpectrum.bugeaud_laurent'
data = work / 'bugeaud-laurent.jsonl'
os.environ.setdefault('LEAN_NUM_THREADS', '2')
if hasattr(sys.stdout, 'reconfigure'):
    sys.stdout.reconfigure(encoding='utf-8')


def report(*args):
    print(*args, flush=True)


def check_export():
    names = {0: ''}
    axioms = set()
    project_thms = set()
    digest = hashlib.sha256()
    with data.open('rb') as f:
        for line in f:
            digest.update(line)
            if b'"ie":' in line or b'"il":' in line:
                continue
            rec = json.loads(line)
            if 'in' in rec:
                val = rec.get('str') or rec['num']
                pre = names[val['pre']]
                names[rec['in']] = (pre + '.' if pre else '') + str(val.get('str', val.get('i')))
            if 'axiom' in rec:
                axioms.add(names[rec['axiom']['name']])
            if 'thm' in rec:
                val = rec['thm']
                name = names[val['name']]
                if name.startswith('BLSpectrum.') and 'value' in val:
                    project_thms.add(name)
    report('Export SHA-256', digest.hexdigest())
    report('Exported axioms', sorted(axioms))
    if axioms != {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Unexpected axioms in exported dependency closure')
    if theorem not in project_thms:
        raise SystemExit('Missing proof in export')
    report('Export contains proof of', theorem)
    (work / 'exported-theorems.txt').write_text(
        '\n'.join(sorted(project_thms)) + '\n', encoding='utf-8')


def main():
    def tool(name, *args, **kw):
        report('Running', name, *args)
        subprocess.run(['lake', 'env', name, *args], cwd=root, check=True, **kw)

    with data.open('wb') as out:
        tool('leanexport', 'BLSpectrum', '--', theorem, stdout=out)
    check_export()
    for checker in ('leanchecker', 'leanchecker-paranoid'):
        tool(checker, '--from-export', os.path.relpath(data, root))
        report('Passed', checker)


if __name__ == '__main__':
    main()
