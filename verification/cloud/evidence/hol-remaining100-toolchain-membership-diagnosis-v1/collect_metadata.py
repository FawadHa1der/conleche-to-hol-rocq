"""Read-only selected-prefix metadata diagnosis authorized by root.

Uses Snapshot.inventory, the metadata pass within Snapshot.tree. Does not use
tree's all-file hashing, finish an auditor, run tools, read /proc, or mutate the
prefix/failed destinations. Output is new repository diagnosis evidence only.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = Path(__file__).absolute().parent


def digest(data): return hashlib.sha256(data).hexdigest()


def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n')


module_path = C / 'hol_remaining100_snapshot_v2.py'
assert digest(module_path.read_bytes()) == '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'
spec = importlib.util.spec_from_file_location('selected_snapshot_metadata_only',module_path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
contract_path = C / 'remaining100-contract-v1.json'
contract_raw = contract_path.read_bytes()
assert digest(contract_raw) == '87d4a7cbf637a23906d736ba707cf55305c0e8618833dd1b57b63eec0f8c1abf'
contract = json.loads(contract_raw)
prefix = Path(contract['prefix'])
assert prefix == Path('/workspace/.proof-native/opam/conleche-linux')
static_path = Path(contract['static32_build']) / 'static32-result.json'
static_raw = static_path.read_bytes()
assert digest(static_raw) == contract['pin_paths'][str(static_path)]
static_result = json.loads(static_raw)
with (OUT / 'selected-static32-result.json').open('xb') as stream: stream.write(static_raw)
log = Path('/workspace/.proof-native/cloud-bootstrap/hol-remaining100-v2.log')
log_raw = log.read_bytes()
with (OUT / 'producer-failure.log').open('xb') as stream: stream.write(log_raw)

snapshots = []
for pass_name in ('before','after'):
    snapshot = module.Snapshot()
    roots = {}
    for selected_root in (prefix/'bin',prefix/'lib'):
        roots[str(selected_root)] = snapshot.inventory(selected_root)
    save('prefix-'+pass_name+'-metadata.json',{'roots':roots,'path_identities':snapshot.paths,
         'scope':'selected bin/lib metadata enumeration only; no prefix file hashing'})
    snapshots.append((roots,snapshot.paths))
before, after = snapshots
assert before == after, 'selected prefix metadata changed between observations'
assert static_path.read_bytes() == static_raw and log.read_bytes() == log_raw
mismatches = []
counts = {}
for root_name, rows in before[0].items():
    counts[root_name] = {'entries':len(rows),'directories':0,'non_directories':0,'mismatches':0}
    for index, (relative, (kind, target)) in enumerate(rows.items()):
        lexical = str(Path(root_name) / relative)
        if kind == stat.S_IFDIR:
            counts[root_name]['directories'] += 1
            continue
        counts[root_name]['non_directories'] += 1
        if target not in static_result['inputs'] and lexical not in static_result['inputs']:
            counts[root_name]['mismatches'] += 1
            row = {'root':root_name,'iteration_index':index,'relative':relative,
                   'lexical_path':lexical,'kind':kind,'canonical_target':target,
                   'lexical_in_pinned_inputs':False,'target_in_pinned_inputs':False}
            if kind == stat.S_IFLNK:
                row['lstat_mode'] = os.lstat(lexical).st_mode
                row['readlink'] = os.readlink(lexical)
                row['resolved_target_mode'] = os.lstat(target).st_mode
                row['resolved_target_is_directory'] = stat.S_ISDIR(row['resolved_target_mode'])
            mismatches.append(row)
save('membership-mismatches.json',{'counts':counts,'mismatches':mismatches,
    'static_result_path':str(static_path),'static_result_sha256':digest(static_raw),
    'static_input_count':len(static_result['inputs']),
    'metadata_unchanged_between_passes':True,
    'first_current_mismatch':mismatches[0] if mismatches else None,
    'actual_failing_path_in_traceback':None,
    'failure_message':'unrecorded selected-toolchain artifact',
    'scope':'Current membership reproduction on retained metadata; no proof/auditor execution.',
    'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'counts':counts,'mismatches':len(mismatches),'first_current_mismatch':mismatches[0] if mismatches else None,
                  'metadata_unchanged_between_passes':True},sort_keys=True))
