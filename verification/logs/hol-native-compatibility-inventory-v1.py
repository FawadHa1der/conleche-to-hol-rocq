"""Read-only native HOL artifact/CRC inspection; never starts the HOL kernel."""
from pathlib import Path
import hashlib
import json
import platform
import re
import subprocess

R = Path(__file__).resolve().parents[3]
L = R / 'port/verification/logs'
D = R / '.proof-native/hol-compatibility-v1'
P = R / '.proof-native/opam/conleche-native'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
tool = P / 'bin/ocamlobjinfo'
prior_path = L / 'rocq-native-toolchain-checkpoint.json'
prior = json.loads(prior_path.read_text())
kernel_text = (D / 'metadata/kernel.objinfo.txt').read_text()
crc_re = re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$', re.M)
kernel_crcs = {n: c for c, n in crc_re.findall(kernel_text)}
artifacts = {}

def add(p, role):
    p = Path(p).absolute()
    if str(p) not in artifacts:
        h = sha(p)
        old = prior['native_artifact_sha256'].get(str(p))
        artifacts[str(p)] = dict(sha256=h, resolved=str(p.resolve()),
            bytes=p.stat().st_size, role=role,
            prior_checkpoint_sha256=old,
            previously_audited_match=h == old if old else None)
    return artifacts[str(p)]

for n in ['ocamlrun', 'ocamlc', 'ocamlobjinfo']:
    add(P / 'bin' / n, 'matching native OCaml tool')
for p in (P / 'lib/ocaml').rglob('*.cmi'):
    add(p, 'native OCaml standard-library interface, inventoried now')
for p in (P / 'lib/ocaml').rglob('*.cma'):
    add(p, 'native OCaml standard-library bytecode archive, inventoried now')
for n in ['dllzarith.so', 'z.cmi', 'q.cmi', 'zarith_version.cmi',
          'zarith.cma', 'META']:
    add(P / 'lib/zarith' / n, 'native Zarith 1.14 artifact, inventoried now')
for p in [P / 'lib/ocaml/stublibs/dllunixbyt.so',
          P / 'lib/ocaml/ld.conf',
          Path('/opt/homebrew/opt/gmp/lib/libgmp.10.dylib'),
          Path('/opt/homebrew/opt/zstd/lib/libzstd.1.dylib')]:
    add(p, 'native loader dependency, inventoried now')

interfaces = []
for path, item in list(artifacts.items()):
    p = Path(path)
    if p.suffix != '.cmi':
        continue
    text = subprocess.check_output([str(tool), str(p)], text=True, timeout=10)
    match = re.search(r'^Unit name: (\S+)$', text, re.M)
    assert match, path
    unit = match.group(1)
    imported = {n: c for c, n in crc_re.findall(text)}
    if unit in kernel_crcs:
        interfaces.append(dict(unit=unit, path=path,
            native_self_crc=imported[unit], kernel_crc=kernel_crcs[unit],
            match=imported[unit] == kernel_crcs[unit]))

obj_text = (D / 'metadata/set_model_param_support.cmo.objinfo.txt').read_text()
cmi_text = (D / 'metadata/set_model_param_support.cmi.objinfo.txt').read_text()
obj_crcs = {n: c for c, n in crc_re.findall(obj_text)}
cmi_crcs = {n: c for c, n in crc_re.findall(cmi_text)}
sample_checks = [dict(unit=n, object_crc=c, kernel_crc=kernel_crcs[n],
                      match=c == kernel_crcs[n])
                 for n, c in obj_crcs.items() if n in kernel_crcs]
sample_unshared = sorted(set(obj_crcs) - set(kernel_crcs))
required_section = obj_text.split('Required globals:', 1)[1].split('\nUses ', 1)[0]
required = [s.strip() for s in required_section.splitlines() if s.strip()]
globals_section = kernel_text.split('Globals defined:', 1)[1].split('Interfaces imported', 1)[0]
defined = set(s.strip() for s in globals_section.splitlines() if s.strip())

otool = {}
for p in [P / 'bin/ocamlrun', P / 'lib/ocaml/stublibs/dllunixbyt.so',
          P / 'lib/zarith/dllzarith.so',
          Path('/opt/homebrew/opt/gmp/lib/libgmp.10.dylib'),
          Path('/opt/homebrew/opt/zstd/lib/libzstd.1.dylib')]:
    otool[str(p)] = subprocess.check_output(['/usr/bin/otool', '-L', str(p)], text=True)

report = dict(status='metadata_only_no_compile_or_kernel_execution',
    platform=platform.platform(), machine=platform.machine(),
    original_toolchain_checkpoint=str(prior_path),
    original_toolchain_checkpoint_sha256=sha(prior_path),
    artifacts=artifacts, kernel_native_interface_comparisons=interfaces,
    native_interface_mismatches=[x for x in interfaces if not x['match']],
    sample_object_kernel_comparisons=sample_checks,
    sample_object_kernel_mismatches=[x for x in sample_checks if not x['match']],
    sample_object_unshared_interfaces=sample_unshared,
    sample_self_crc_matches_interface=(obj_crcs['Set_model_param_support'] ==
                                       cmi_crcs['Set_model_param_support']),
    sample_required_globals=required,
    sample_required_globals_absent=sorted(set(required)-defined),
    native_dynamic_dependencies=otool,
    shared_cache_limit='libSystem is supplied by the macOS shared cache; the '
                       'referenced install name/version is recorded, not a fabricated file hash.',
    provenance_limit='The existing native tool checkpoint authenticates the three '
                     'tools. Additional standard-library, C-stub, GMP and zstd '
                     'identities are newly inventoried, not previously audited.',
    compatibility_limit='Matching version/magic, readable objects, CRCs and primitive '
                        'names do not establish native kernel execution. No old '
                        'Linux process identity is transferred.')
out = L / 'hol-native-compatibility-inventory-v1.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(dict(path=str(out), sha256=sha(out), artifacts=len(artifacts),
    interface_comparisons=len(interfaces),
    native_interface_mismatches=report['native_interface_mismatches'],
    sample_comparisons=len(sample_checks),
    sample_mismatches=report['sample_object_kernel_mismatches'],
    missing_globals=report['sample_required_globals_absent'])))
