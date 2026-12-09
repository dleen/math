"""Run the scoped build and audit every owned compiled theorem, including private checks.

Run from lean/: python3 DleenMath/IntervalEndpoints/VerifyPaper18.py
The public #print audit uses a temporary owned file, deleted in a finally block.
The complete compiled-declaration dependency audit also runs on stdin.
"""
from pathlib import Path
import json
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parent
root = base.parents[1]
owned = [root/'DleenMath/IntervalEndpointsNearRepetitions.lean', *sorted(base.glob('*.lean'))]
for path in owned:
    text = path.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', text), path
    assert '#print axioms' not in text, path
    assert all(line.rstrip() == line for line in text.splitlines()), path
version = subprocess.run(['lake','env','lean','--version'], cwd=root, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True).stdout
assert 'version 4.36.0,' in version
manifest = json.loads((root/'lake-manifest.json').read_text())
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
assert mathlib['inputRev'] == 'v4.36.0'
build = subprocess.run(['lake','build','DleenMath.IntervalEndpointsNearRepetitions'], cwd=root,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if build.returncode:
    print(build.stdout, end="")
    raise SystemExit(build.returncode)
assert 'warning:' not in build.stdout, build.stdout
lean = r'''import DleenMath.IntervalEndpointsNearRepetitions
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, info) =>
    let s := name.toString
    if info.isTheorem && (s.startsWith "DleenMath.IntervalEndpoints." ||
        s.startsWith "_private.DleenMath.IntervalEndpoints.") then some name else none).toArray
  let names := names.qsort Name.quickLt
  for name in names do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Nonstandard dependency {dep} in {name}"
    liftIO <| IO.println s!"THEOREM|{name}|{String.intercalate "," (deps.toList.map Name.toString)}"
  liftIO <| IO.println s!"AUDITED|{names.size}"
'''
audit = subprocess.run(['lake','env','lean','--stdin'], cwd=root, input=lean, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if audit.returncode:
    print(audit.stdout, end="")
    raise SystemExit(audit.returncode)
records = [line.split('|',2) for line in audit.stdout.splitlines() if line.startswith('THEOREM|')]
count = next(int(line.split('|')[1]) for line in audit.stdout.splitlines() if line.startswith('AUDITED|'))
assert count == len(records)
assert len({r[1] for r in records}) == count
union = {d for _,_,deps in records for d in deps.split(',') if d}
assert union == {'propext','Classical.choice','Quot.sound'}, union
source_public = []
for path in owned:
    clean = re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())
    names = re.findall(r'^(?:@\[[^\]]*\]\s*)?theorem\s+(\w+)', clean, re.M)
    if names:
        namespace = re.search(r'^namespace\s+(\S+)', clean, re.M).group(1)
        source_public.extend(namespace+'.'+name for name in names)
compiled_names = {r[1] for r in records}
assert set(source_public) <= compiled_names, sorted(set(source_public)-compiled_names)
public = len(source_public)
private = sum(len(re.findall(r'^private theorem\s+\w+', p.read_text(), re.M)) for p in owned)
row_checks = sum(len(re.findall(r'^private theorem\s+check(?:One|Two)_\d+', p.read_text(), re.M)) for p in owned)
summary = '\n'.join([
    f'Owned Lean files: {len(owned)}',
    f'Public source theorems: {public}',
    f'Private source theorems: {private}',
    f'Private finite row checks: {row_checks}',
    f'Compiled theorem declarations audited: {count}',
    'Axiom union: [propext, Classical.choice, Quot.sound]',
    'Nonstandard axioms: []',
    'Forbidden-token occurrences: 0',
    'Permanent #print axioms commands: 0',
    'Trailing-whitespace occurrences: 0',
])+'\n'
# Independently run the specifically requested public #print audit. The source
# inventory was captured before this temporary checker is created.
checker = None
try:
    with tempfile.NamedTemporaryFile(mode='w', prefix='Paper18AxiomCheck',
                                     suffix='.lean', dir=base, delete=False) as out:
        checker = Path(out.name)
        out.write('import DleenMath.IntervalEndpointsNearRepetitions\n')
        for name in sorted(source_public):
            out.write('#print axioms ' + name + '\n')
    printed = subprocess.run(['lake', 'env', 'lean', str(checker.relative_to(root))],
                             cwd=root, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    assert printed.returncode == 0, printed.stdout
    assert 'warning:' not in printed.stdout, printed.stdout
    assert len(re.findall(r"does not depend on any axioms|depends on axioms:",
                          printed.stdout)) == public, printed.stdout
finally:
    if checker is not None:
        checker.unlink(missing_ok=True)
assert not list(base.glob('Paper18AxiomCheck*.lean'))
summary += f'Public #print axioms checks: {public}\nTemporary audit files remaining: 0\n'
(base/'AXIOMS.txt').write_text(audit.stdout + '\nPUBLIC #print axioms AUDIT\n' + printed.stdout)
(base/'VERIFICATION.txt').write_text(
    '$ lake env lean --version\n'+version+
    f'Mathlib input revision: {mathlib["inputRev"]}\nMathlib commit: {mathlib["rev"]}\n\n'+
    '$ lake build DleenMath.IntervalEndpointsNearRepetitions\n'+build.stdout+'\n'+summary)
print(build.stdout,end='')
print(summary,end='')
