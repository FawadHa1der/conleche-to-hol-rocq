#!/usr/bin/env python3
"""Preserve only completed HOL static32 records; never execute proofs or mutate inputs."""
import collections
import datetime
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/hol-linux-static32-v1')
EVIDENCE = Path('/workspace/.proof-native/hol-linux-static32-evidence-v1')
HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'whole-static32-generation.tar.gz'
TERMINAL = CLOUD / 'evidence/hol-static32-actual-launch-v1'
COMPLETED_AUDIT = CLOUD / 'evidence/hol-static32-completed-audit-v1'
FLAGS = {'proof_acceptance': False, 'port_proof_acceptance': False, 'full_port_complete': False}
ANCHORS = {'static32-result.json':'d8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389',
           'static32-ledger.json':'ddbd51a5804cd364b10ae21f6f0c6fc180d4fe9f38f83af3ec77d71e566a77dd'}

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def save(name, row):
    path = HERE / name
    with path.open('x') as stream:
        stream.write(json.dumps(row, indent=2, sort_keys=True, allow_nan=False) + '\n')
        stream.flush(); os.fsync(stream.fileno())
    path.chmod(0o444)
    return {'path': str(path), 'sha256': sha(path)}

def identity(path, directory_timestamps=True):
    s = path.lstat()
    row = {'mode': s.st_mode, 'uid': s.st_uid, 'gid': s.st_gid, 'device': s.st_dev,
           'inode': s.st_ino, 'nlink': s.st_nlink}
    if stat.S_ISDIR(s.st_mode) and not directory_timestamps:
        row.pop('nlink')  # Unrelated sibling directories may be created concurrently.
    if not stat.S_ISDIR(s.st_mode) or directory_timestamps:
        row.update(size=s.st_size, mtime_ns=s.st_mtime_ns, ctime_ns=s.st_ctime_ns)
    if stat.S_ISREG(s.st_mode):
        row.update(kind='file', sha256=sha(path))
    elif stat.S_ISDIR(s.st_mode):
        row.update(kind='directory')
    elif stat.S_ISLNK(s.st_mode):
        row.update(kind='symlink', link_target=os.readlink(path), resolved=str(path.resolve(strict=True)))
    else:
        raise RuntimeError('unsupported special original node: ' + str(path))
    return row

def walk(path):
    yield path
    if stat.S_ISDIR(path.lstat().st_mode):
        for child in sorted(path.iterdir()):
            yield from walk(child)

for name,digest in ANCHORS.items():assert sha(BUILD/name)==digest
result=read(BUILD/'static32-result.json');ledger=read(BUILD/'static32-ledger.json')
assert result['status']=='fresh_static32_exact137_exports_and_state_extension_passed'
assert result['full_port_complete'] is False and result['port_proof_acceptance'] is False
assert result['ledger_sha256']==ANCHORS['static32-ledger.json']
assert len(ledger['exports'])==137 and result['baseline_project_units_replayed_if_passed']==242
assert result['historical_mathematical_compile_argv_recovered'] is False
assert result['historical_ordered_compiler_opens_recovered'] is False and result['historical_registry_identity_claimed'] is False
collection=read(TERMINAL/'outer-session-collection.json');outer=read(TERMINAL/'outer-outcome.json');preflight=read(TERMINAL/'preflight.json')
assert collection['arguments']['session_id']==52036 and collection['tool_result']['exit_code']==0
assert collection['tool_result']['chunk_id']=='dc0cff'
assert json.loads(collection['tool_result']['output'])==outer and outer['outer_exit_code']==0
launch_path=CLOUD/'static32-root-launch-plan-v1.json';assert sha(launch_path)=='f9eacb60b7997aca7d176452dca436fd66bed8b28e7333a4c74f1960c3afd441'
launch=read(launch_path);assert launch['command_argv']==outer['command_argv']==preflight['command_argv']
plan_path=CLOUD/'static32-linux-plan-v1.json';assert sha(plan_path)==launch['plan_sha256']=='1652bf0ad4339cef0a97b359fa3cd08ecd61eaeaee4ea802d71c995fa7c67e3f'
plan=read(plan_path);assert len(plan['source_units'])==32 and len(plan['recipe'])==38
prefix=Path(result['prefix'])
external={ROOT/path:digest for path,digest in preflight['checked_inputs'].items()}
external.update({ROOT/path:digest for path,digest in plan['source_and_helper_pins'].items()})
for unit in plan['source_units']:
    source=ROOT/unit['source'];assert sha(source)==sha(BUILD/source.name)==unit['sha256']
    external[source]=unit['sha256']
for path,digest in result['inputs'].items():
    p=Path(path)
    if p.is_relative_to(BUILD) or p.is_relative_to(EVIDENCE) or p.is_relative_to(prefix):continue
    if p.is_relative_to(ROOT) or p.suffix=='.json':external[p]=digest
# Copy frozen plan/review/launch controls. The completed auditor is terminal and
# explicitly authorized by root; no unfinished output or active native job is read.
gate_path=CLOUD/'static32-root-execution-gate-v1.json';gate=read(gate_path)
for path,digest in gate['bound_files_sha256'].items():external[CLOUD/path]=digest
static_names=['rebuild_hol_static32.py','static32-linux-plan-v1.json','static32-root-launch-plan-v1.json','static32-root-execution-gate-v1.json',
    'hol-static32-independent-source-review-v1.json','hol-static32-completed-auditor-independent-source-review-v3.json',
    'hol-static32-validator-source-v3.md','review_hol_static32_v3.py','static32_prestate.ml','static32_ledger.ml',
    'evidence/static32-root-source-review-v1/review.json','evidence/static32-validator-root-source-v3/review.json']
for path in [*[CLOUD/name for name in static_names],*TERMINAL.iterdir(),*COMPLETED_AUDIT.iterdir(),Path(outer['outer_log']),Path(__file__).resolve()]:
    assert path.is_file() and not path.is_symlink(),path
    external[path]=sha(path)
assert sha(COMPLETED_AUDIT/'report.json')=='c0d8346622fba7fe0fa8c9941765a41ac6851f1c00a7d5fbbe7d0470cae99000'
assert sha(CLOUD/'rebuild_hol_static32.py')==launch['driver_sha256']=='14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445'
for directory in ('static32-source-review-v1','static32-independent-source-v1','static32-validator-source-v3','static32-validator-root-source-v3'):
    for path in (CLOUD/'evidence'/directory).rglob('*'):
        if path.is_file():
            assert not path.is_symlink();external[path]=sha(path)
for path,digest in external.items():
    assert not path.is_relative_to(prefix),'installed prefix must be referenced, not copied'
    assert sha(path)==digest,path
assert len(result['commands'])==38
assert {Path(row['attempt']) for row in result['commands']}==set(EVIDENCE.iterdir())
for position,(record,recipe) in enumerate(zip(result['commands'],plan['recipe'])):
    attempt=Path(record['attempt']);receipt_path=attempt/'receipt.json'
    assert attempt.parent==EVIDENCE and sha(receipt_path)==record['receipt_sha256']
    receipt=read(receipt_path)
    assert receipt['command']==record['command']==recipe['command']
    assert receipt['cwd']==record['cwd']==str(BUILD)
    assert receipt['status']==record['status']=='command_passed_not_proof_accepted'
    assert type(receipt['exit_code']) is int and receipt['exit_code']==0 and receipt['failure'] is None
    assert receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False
    assert receipt['runner_sha256']==record['runner_sha256']==sha(CLOUD/'linux_job.py')
    assert receipt['policy']['rss_cap_bytes']==1073741824 and receipt['policy']['reserve_bytes']==7516192768
    assert receipt['policy']['timeout_seconds']==recipe['seconds']
    assert receipt['outputs']==record['outputs']
    for path,digest in receipt['outputs'].items():assert sha(path)==digest
    assert set(p.name for p in attempt.iterdir())=={'receipt.json',*receipt['evidence_files']}
    for name,digest in receipt['evidence_files'].items():
        assert Path(name).name==name and sha(attempt/name)==digest
    # Current generation and copied controls are rehashed. Prior/prefix artifacts
    # retain their exact receipt input anchors without duplicating those trees.
    for path,digest in receipt['inputs'].items():
        p=Path(path)
        if p.is_relative_to(BUILD) or p.is_relative_to(EVIDENCE) or p in external:assert sha(p)==digest
replay=read(Path(result['replay_attempt'])/'receipt.json')
assert result['commands'][-1]['label']=='static32_replay' and replay['elapsed_seconds']==321.63315272800173
predecessor_roots={key:result[key] for key in ('core_build','foundation_build','checker5_build','base32_build','base64_build','relational11_build','table21_build','checked_parts56_build','checked_parts4_build')}
reference_index={'schema':'hol_static32_recorded_input_references_v1','source_result':{'path':str(BUILD/'static32-result.json'),'sha256':ANCHORS['static32-result.json']},
    'all_recorded_inputs_sha256':result['inputs'],'recorded_input_count':len(result['inputs']),
    'prior210_generation_roots':predecessor_roots,'installed_prefix':str(prefix),
    'prefix_recorded_inputs_count':sum(Path(path).is_relative_to(prefix) for path in result['inputs']),
    'not_copied_input_references':{path:digest for path,digest in result['inputs'].items() if Path(path) not in external and not Path(path).is_relative_to(BUILD) and not Path(path).is_relative_to(EVIDENCE)},
    'scope':'All raw input anchors retained; prefix and prior binary/source generations are references, not a duplicated toolchain. Current build/evidence plus original32 sources and frozen metadata/controls are copied. Root completed audit separately verifies full actual input provenance.',**FLAGS}
refs_ref=save('recorded-input-references.json',reference_index);external[Path(refs_ref['path'])]=refs_ref['sha256']
scope={'schema':'hol_static32_actual_preservation_scope_v1','build':str(BUILD),'evidence':str(EVIDENCE),'anchors':ANCHORS,
    'source_units':32,'command_receipts':38,'outer_exit_code':0,'outer_finished_utc':outer['finished_utc'],
    'runtime_elapsed_seconds':replay['elapsed_seconds'],'recorded_export_count':len(ledger['exports']),
    'recorded_new_definition_count':ledger['new_definitions_observed'],'bounded_project_prefix':242,
    'predecessor_project_prefix':210,'prior210_refs':predecessor_roots,
    'checked_parts4_result_sha256':result['checked_parts4_result_sha256'],'checked_parts4_ledger_sha256':result['checked_parts4_ledger_sha256'],
    'checked_parts4_actual_review_sha256':result['checked_parts4_actual_review_sha256'],
    'recorded_input_reference_index':refs_ref,'completed_root_audit':{'path':str(COMPLETED_AUDIT/'report.json'),'sha256':sha(COMPLETED_AUDIT/'report.json')},
    'historical_registry446_or_stage2_claimed':False,'original_historical_compile_argv_claimed':False,
    'source_repairs_performed':False,'compiler_or_HOL_launched_by_preserver':False,'proof_lock_acquired':False,
    'success_certificate_issued':False,'new_correspondence_acceptance_created':False,**FLAGS,
    'scope':'Exact generation/record preservation only. 32 selected units after210; preserves completed root audit as an input but does not issue further proof/port acceptance or registry446/stage2 claims.'}
scope_ref=save('preservation-scope.json',scope);external[Path(scope_ref['path'])]=scope_ref['sha256']
for path,digest in external.items():assert sha(path)==digest

def inventory():
    rows = {}
    for label,root in (('generation/build',BUILD),('generation/evidence',EVIDENCE)):
        for p in walk(root):
            name=label+('/'+str(p.relative_to(root)) if p!=root else '')
            rows[name]={'original_path':str(p),**identity(p)}
    for p, digest in sorted(external.items()):
        row = identity(p)
        assert row['kind'] == 'file' and row['sha256'] == digest
        rows['external/' + str(p).lstrip('/')] = {'original_path': str(p), **row}
    bindings = {}
    for p in [BUILD, EVIDENCE, *external]:
        for parent in p.parents:
            key = str(parent)
            if key not in bindings:
                bindings[key] = identity(parent, directory_timestamps=False)
    return {'schema': 'complete_hol_static32_generation_inventory_v1',
            'entries': rows, 'ancestor_bindings': bindings, 'atime_excluded_because_reads_may_update_it': True,
            'external_ancestor_directory_times_and_nlink_excluded_because_unrelated_siblings_may_change': True, **FLAGS}

before = inventory()
before_ref = save('inventory-before.json', before)
print(json.dumps({'stage': 'before_inventory_frozen', 'entries': len(before['entries']),
                  'regular_bytes': sum(r['size'] for r in before['entries'].values() if r['kind'] == 'file'),
                  'inventory_sha256': before_ref['sha256']}), flush=True)
with ARCHIVE.open('xb') as output:
    with gzip.GzipFile(filename='', mode='wb', fileobj=output, compresslevel=1, mtime=0) as compressed:
        with tarfile.open(mode='w|', fileobj=compressed, format=tarfile.PAX_FORMAT, dereference=False) as archive:
            for name, row in sorted(before['entries'].items()):
                archive.add(row['original_path'], arcname=name, recursive=False)
            archive.add(before_ref['path'], arcname='preservation/inventory-before.json', recursive=False)
    output.flush(); os.fsync(output.fileno())
print(json.dumps({'stage': 'archive_created', 'path': str(ARCHIVE), 'bytes': ARCHIVE.stat().st_size}), flush=True)
seen = set(); checked_bytes = 0; stored_hashes = {}
with tarfile.open(ARCHIVE, mode='r|gz') as archive:
    for member in archive:
        name = member.name.rstrip('/')
        assert name not in seen and not name.startswith('/') and '..' not in Path(name).parts
        seen.add(name)
        if name == 'preservation/inventory-before.json':
            assert member.isfile()
            assert hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest() == before_ref['sha256']
            continue
        expected = before['entries'][name]
        assert member.uid == expected['uid'] and member.gid == expected['gid']
        assert member.mode == stat.S_IMODE(expected['mode'])
        assert abs(float(member.mtime) - expected['mtime_ns'] / 1e9) < 0.000001
        if expected['kind'] == 'file':
            assert member.isfile() or member.islnk()
            if member.islnk():
                digest = stored_hashes[member.linkname]
            else:
                assert member.size == expected['size']
                digest = hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest()
                checked_bytes += member.size
            assert digest == expected['sha256']; stored_hashes[name] = digest
        elif expected['kind'] == 'directory':
            assert member.isdir()
        else:
            assert member.issym() and member.linkname == expected['link_target']
assert seen == set(before['entries']) | {'preservation/inventory-before.json'}
after = inventory()
assert after == before, 'original file/directory/alias bytes or identities changed during archive/readback'
after_ref = save('inventory-after.json', after)
assert after_ref['sha256'] == before_ref['sha256']
ARCHIVE.chmod(0o444)
manifest={'schema':'whole_hol_static32_actual_generation_archive_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'complete_archive_stream_readback_and_unchanged_original_inventory_verified',
    'archive':{'path':str(ARCHIVE),'sha256':sha(ARCHIVE),'bytes':ARCHIVE.stat().st_size,'format':'gzip level1, POSIX PAX tar, no symlink dereference'},
    'inventory_before':before_ref,'inventory_after':after_ref,'preservation_scope':scope_ref,'recorded_input_references':refs_ref,
    'preservation_script':{'path':str(Path(__file__).resolve()),'sha256':sha(__file__)},
    'build_counts':dict(collections.Counter(row['kind'] for name,row in before['entries'].items() if name.startswith('generation/build'))),
    'evidence_counts':dict(collections.Counter(row['kind'] for name,row in before['entries'].items() if name.startswith('generation/evidence'))),
    'external_source_control_file_count':len(external),'archive_member_count':len(seen),'readback_regular_bytes':checked_bytes,
    'source_original_and_staged_bytes_checked':32,'whole_current_build_and_all38_attempts_included':True,
    'before_after_byte_and_identity_inventory_equal':True,'archive_complete_member_set_equal':True,'archive_all_regular_file_bytes_rehashed':True,
    'archive_modes_uid_gid_mtime_and_symlink_targets_checked':True,'requires_split_for_64MiB_transport':ARCHIVE.stat().st_size>64*1024**2,
    'installed_prefix_or_prior_binary_generations_duplicated':False,'prior210_and_prefix_exact_recorded_input_hashes_bound':True,
    'originals_modified':False,'source_repairs_performed':False,'compiler_or_HOL_launched_by_preserver':False,'proof_lock_acquired':False,
    'active_native_stage_or_output_accessed':False,'success_certificate_issued':False,'new_correspondence_acceptance_created':False,**FLAGS,
    'scope':'Whole completed static32 generation preservation with32 original sources, frozen controls/launch/terminal/root-audit metadata and prior210 hash references. No duplicated installed prefix, no new compiler run, no whole-port/registry446/stage2 acceptance.'}
manifest_ref=save('archive-manifest.json',manifest)
print(json.dumps({'stage':'complete','archive':manifest['archive'],'manifest':manifest_ref,'build_counts':manifest['build_counts'],
                  'evidence_counts':manifest['evidence_counts'],'external_files':len(external),'members':len(seen),
                  'split_required':manifest['requires_split_for_64MiB_transport']}),flush=True)
