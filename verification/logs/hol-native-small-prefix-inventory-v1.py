"""Docker read-only bytecode metadata; does not link or execute a kernel."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

R = Path('/work/port')
L = R / 'verification/logs'
O = Path(subprocess.check_output(['ocamlc', '-where'], text=True).strip())
Z = Path(subprocess.check_output(['ocamlfind', 'query', 'zarith'], text=True).strip())
H = Path('/usr/share/hol-light')
B = Path('/tmp/conleche-field-debug')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
kernel_text = subprocess.check_output(['ocamlobjinfo', str(B/'kernel')], text=True)
kernel_units = set(re.findall(r"compilation unit `([^']+)'", kernel_text))
crc_re = re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$', re.M)
kernel_crcs = {n: c for c, n in crc_re.findall(kernel_text)}
paths = [O/'stdlib.cma', O/'unix/unix.cma', O/'dynlink/dynlink.cma',
         Z/'zarith.cma', H/'bignum.cmo', H/'hol_loader.cmo', H/'hol_fast.cmo',
         B/'debug_field.cmo']
artifacts = {}
units = {}
for p in paths:
    text = subprocess.check_output(['ocamlobjinfo', str(p)], text=True)
    artifacts[str(p)] = dict(sha256=sha(p), bytes=p.stat().st_size,
                             objinfo=text)
    for block in text.split('Unit name: ')[1:]:
        name = block.splitlines()[0]
        imported = {n: c for c, n in crc_re.findall(block)}
        required = block.split('Required globals:', 1)[1].split('Uses unsafe features:', 1)[0].split()
        assert name not in units
        units[name] = dict(artifact=str(p), self_crc=imported.get(name),
                           imports=imported, required_globals=required,
                           force_link='Force link: yes' in block)
roots = {'Hol_fast', 'Debug_field'} | {n for n, x in units.items() if x['force_link']}
closure = set()
todo = list(roots)
while todo:
    n = todo.pop()
    if n in closure:
        continue
    assert n in units, ('missing candidate global', n)
    closure.add(n)
    todo.extend(units[n]['required_globals'])
comparisons = []
for n in sorted(closure):
    for dep, crc in units[n]['imports'].items():
        if dep in kernel_crcs:
            comparisons.append(dict(unit=n, imported=dep, crc=crc,
                original_kernel_crc=kernel_crcs[dep], match=crc==kernel_crcs[dep]))
sources = {}
for p in [H/'hol_loader.ml', H/'hol_fast_src.ml', H/'hol_fast_inlined.ml',
          H/'inline_load.ml', B/'debug_field.ml']:
    sources[str(p)] = dict(sha256=sha(p), bytes=p.stat().st_size)
report = dict(status='metadata_only_fallback_not_linked_or_executed',
    kernel_sha256=sha(B/'kernel'), original_kernel_unit_count=len(kernel_units),
    original_archives_and_objects=artifacts, original_source_snapshots=sources,
    roots=sorted(roots), required_closure=sorted(closure),
    closure_size=len(closure), units=units,
    outside_original_kernel_units=sorted(closure-kernel_units),
    interface_comparison_count=len(comparisons),
    mismatches=[x for x in comparisons if not x['match']],
    comparisons=comparisons,
    proposed_source_free_operation='A separately reviewed linker-only command '
      'could assemble these original Linux bytecode archives/objects, using '
      'original Linux interface paths and native C stubs. No proof source '
      'recompilation is implied or authorized.',
    semantics='This is a candidate minimal HOL core plus the unchanged quit-only '
      'control module. It is not the full862-unit kernel or a restoration of '
      'either current proof parent. Exact source proof objects would require '
      'separate staged admission afterward.',
    provenance_limit='All current original artifact hashes are recorded and '
      'their required interface closure is checked against the exact kernel. '
      'An interface CRC does not authenticate implementation byte equality '
      'inside the already linked kernel; the old full link command and linked '
      'object hashes were not reconstructed. This candidate cannot be called '
      'an extracted byte-identical kernel prefix without additional evidence.',
    limits_unchanged=True, linux_parent_mutations=False)
p = L/'hol-native-small-prefix-inventory-v1.json'
assert not p.exists()
p.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(dict(path=str(p), sha256=sha(p), closure_size=len(closure),
    outside_original_kernel_units=report['outside_original_kernel_units'],
    interface_comparisons=len(comparisons), mismatches=report['mismatches'])))
