#!/usr/bin/env python3
"""Source-only diagnosis/patch proposal plus preserved-metadata review.

Never reads a live build, tool prefix, or archive payload. Never edits the
original source, runs proof/dependency tools, or acquires a proof lock.
"""
import collections
import datetime
import difflib
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
PRESERVED = CLOUD / 'evidence/worker-count-decision-main-failure-v1'
RELATIVE = 'rocq/SourceParallelWorkerQueueMutexAvailability.v'
SOURCE = ROOT / RELATIVE
ARCHIVE_SHA = 'b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c'
MANIFEST_SHA = '9568538503f506ae93d26401756d30fd37c6ef820fbb88d435453cd235748957'
READS = {}


def read(path):
    path = Path(path)
    assert path.is_relative_to(ROOT), path
    assert path.suffix in {'.v', '.json', '.py', '.log', '.md', '.patch'}, path
    assert '/.proof-native/' not in str(path), path
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if path in READS:
        assert READS[path] == digest, ('input changed', path)
    READS[path] = digest
    return data


def checked(path, digest):
    data = read(path)
    assert hashlib.sha256(data).hexdigest() == digest, path
    return data


def save(name, data):
    path = HERE / name
    with path.open('xb') as stream:
        stream.write(data)
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}


def main():
    read(Path(__file__))
    manifest = json.loads(checked(PRESERVED / 'archive-manifest.json', MANIFEST_SHA))
    assert manifest['archive']['sha256'] == ARCHIVE_SHA
    assert manifest['archive']['bytes'] == 290140226
    # Stat only; no archive payload read/hash/readback in this independent review.
    assert Path(manifest['archive']['path']).stat().st_size == manifest['archive']['bytes']
    before_bytes = checked(manifest['inventory_before']['path'], manifest['inventory_before']['sha256'])
    after_bytes = checked(manifest['inventory_after']['path'], manifest['inventory_after']['sha256'])
    assert before_bytes == after_bytes
    inventory = json.loads(before_bytes)
    entries = inventory['entries']
    counts = collections.Counter(row['kind'] for name, row in entries.items()
                                  if name == 'generation' or name.startswith('generation/'))
    assert dict(counts) == manifest['generation_counts'] == {'directory': 1736, 'file': 21128}
    assert sum(name.startswith('external/') for name in entries) == manifest['external_source_control_file_count'] == 1764
    assert len(entries) == 24628
    assert len(entries) + 1 == manifest['archive_member_count'] == 24629
    regular_bytes = sum(row['size'] for row in entries.values() if row['kind'] == 'file')
    assert regular_bytes == manifest['readback_regular_bytes'] == 659590433
    assert all(row['kind'] in {'file', 'directory'} for row in entries.values())
    assert all(row['kind'] == 'directory' for row in inventory['ancestor_bindings'].values())
    for key in ('whole_generation_included', 'before_after_byte_and_identity_inventory_equal',
                'archive_complete_member_set_equal', 'archive_all_regular_file_bytes_rehashed',
                'archive_modes_uid_gid_mtime_and_symlink_targets_checked'):
        assert manifest[key] is True
    for key in ('proof_acceptance', 'full_port_complete', 'certificate_issued',
                'new_recursive_kernel_executed', 'reusable_origin_created',
                'source_repairs_performed', 'proof_lock_acquired'):
        assert manifest[key] is False

    failure = json.loads(checked(manifest['failure_scope']['path'], manifest['failure_scope']['sha256']))
    preservation_source = checked(manifest['preservation_script']['path'], manifest['preservation_script']['sha256'])
    collection = json.loads(read(PRESERVED / 'preservation-collection.json'))
    assert collection['archive_manifest']['sha256'] == MANIFEST_SHA
    assert collection['exit_code'] == 0
    preservation_log = checked(collection['preservation_log']['path'], collection['preservation_log']['sha256'])
    stages = [json.loads(line) for line in preservation_log.decode().splitlines()]
    assert stages[-1]['stage'] == 'complete'
    assert stages[-1]['manifest']['sha256'] == MANIFEST_SHA
    assert stages[-1]['archive'] == manifest['archive']
    outer = json.loads(checked(failure['outer_collection']['path'], failure['outer_collection']['sha256']))
    assert outer['result']['exit_code'] == 1
    terminal = json.loads(outer['result']['output'])
    assert terminal['outer_exit_code'] == failure['outer_exit_code'] == 1
    assert terminal['finished_utc'] == failure['outer_finished_utc']
    assert failure['failed_module'] == 'SourceParallelWorkerQueueMutexAvailability'
    assert failure['successful_prefix_modules'] == 1713
    assert failure['successful_new_compiles'] == 1444
    assert failure['reused_partial_certificate_objects'] == 269
    assert failure['command_receipts'] == 2 + 1444 + 1 == 1447
    assert failure['failed_actual_dependency_position_one_based'] == 1714
    assert 'line 302' in failure['raw_failure_log']
    assert 'Found no subterm matching "Q.actors Packet (W.scheduler s) actor"' in failure['raw_failure_log']
    assert 'in Quiet.' in failure['raw_failure_log']
    assert failure['observed_failed_attempt_files'] == [
        'admission.json', 'command.log', 'receipt.json', 'request.json', 'samples.jsonl']
    attempt = Path(failure['failed_receipt']['receipt']).parent
    metadata_attempt_files = sorted(Path(name).name for name, row in entries.items()
                                    if row['kind'] == 'file' and Path(row['original_path']).parent == attempt)
    assert metadata_attempt_files == failure['observed_failed_attempt_files']
    # The note's four raw files are admission/log/request/samples, plus the receipt itself.
    for name, expected in failure['anchors'].items():
        assert entries['generation/' + name]['sha256'] == expected
    failed_relative = str(Path(failure['failed_receipt']['receipt']).relative_to(Path(failure['build'])))
    assert entries['generation/' + failed_relative]['sha256'] == failure['failed_receipt']['receipt_sha256']
    assert 'generation/SourceParallelWorkerQueueMutexAvailability.vo' not in entries
    assert 'generation/compiled/SourceParallelWorkerQueueMutexAvailability.json' not in entries

    original = read(SOURCE).decode()
    original_sha = hashlib.sha256(original.encode()).hexdigest()
    assert entries['generation/SourceParallelWorkerQueueMutexAvailability.v']['sha256'] == original_sha
    assert entries['external/' + str(SOURCE).lstrip('/')]['sha256'] == original_sha
    dependency_names = [
        'SourceParallelWorkerClaimMachine.v', 'SourceSchedulerQueueActorAmbientExecution.v',
        'SourceSchedulerQueueActorState.v', 'SourceSchedulerActorQuiet.v',
        'SourceSchedulerDeferredCallerState.v', 'SourceTypedRefQuiet.v',
        'SourceTypedRefGetCall.v', 'SourceSchedulerQueueActorExecution.v',
        'SourceParallelInstallBody.v', 'SourcePromiseCallerPhysical.v',
    ]
    for filename in dependency_names:
        data = read(ROOT / 'rocq' / filename)
        assert entries['generation/' + filename]['sha256'] == hashlib.sha256(data).hexdigest()

    start = original.index('Theorem selected_count_available ')
    proof_start = original.index('\nProof.\n', start) + len('\nProof.\n')
    proof_end = original.index('\nQed.', proof_start)
    old = ' unfold Q.caller in Quiet;rewrite ReturnedControl in Quiet;exact(proj2 Quiet).'
    new = (' change(SourceSchedulerActorQuiet.Valid Packet actor\n'
           '  (Q.assemble Packet(Q.shared Packet(W.scheduler s))\n'
           '   (Q.actors Packet(W.scheduler s)actor)))in Quiet.\n'
           ' rewrite ReturnedControl in Quiet;exact(proj2 Quiet).')
    assert original.count(old) == 1
    assert old in original[proof_start:proof_end]
    proposed = original.replace(old, new)
    assert proposed[:proof_start] == original[:proof_start]
    new_end = proposed.index('\nQed.', proof_start)
    assert proposed[new_end:] == original[proof_end:]
    statement = original[start:proof_start - len('\nProof.\n')]
    patch = ''.join(difflib.unified_diff(original.splitlines(keepends=True), proposed.splitlines(keepends=True),
                                       fromfile='a/' + RELATIVE, tofile='b/' + RELATIVE))
    patch_ref = save('proposed-proof-only.patch', patch.encode())
    for path, digest in list(READS.items()):
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, ('terminal source/metadata hash', path)
    report = {
        'schema': 'worker_queue_mutex_availability_source_repair_proposal_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'minimal_proof_only_repair_proposed_not_applied_or_compiled',
        'reviewer': '/root/hol_audit',
        'original_source': {'path': str(SOURCE), 'sha256': original_sha},
        'proposed_in_memory_source_sha256': hashlib.sha256(proposed.encode()).hexdigest(),
        'proposed_patch': patch_ref,
        'theorem_statement_sha256': hashlib.sha256(statement.encode()).hexdigest(),
        'all_text_outside_selected_proof_body_identical': True,
        'old_proof_line': old, 'replacement_proof_lines': new,
        'derivation': [
            'W.initialized_scheduler returns AmbientExecution.Valid for W.scheduler s. Its conjunction is Q.Valid /\\ Q.Quiet /\\ ActiveProtocol.Valid /\\ Only /\\ Finite; proj1(proj2 Physical) is therefore the correct Q.Quiet invariant.',
            'Q.Quiet is forall who, ActorQuiet.Valid Packet who (Q.caller Packet who scheduler). Specializing actor yields the needed local invariant, independent of mutex ownership or any count value.',
            'Q.caller is definitionally Q.assemble shared (Q.actors scheduler actor). The proposed change supplies this exact convertible presentation explicitly. ReturnedControl then rewrites the literal Q.actors expression to Q.Ready(Return answer).',
            'Q.assemble on Q.Ready reduces to DeferredCallerState.Ready with the same shared scheduler. The second conjunct of ActorQuiet.Valid is CountReady, which on Ready reduces to TypedRefQuiet.Quiet of the actual count-reference thread.',
            'countPhase on Ready is threads (D.count_ref (R.raw Packet (Q.shared Packet (W.scheduler s)))) actor. TypedRefQuiet.Quiet is Idle or some Returned reply, definitionally identical to G.Available nat unit actor (count_reference s). Thus exact(proj2 Quiet) discharges the unchanged goal.',
        ],
        'diagnostic_limit': 'The preserved log establishes the rewrite found no matching actor subterm after unfold. Without a compiler/proof-state replay this review does not claim the precise printed intermediate reduction or successful tactic execution; the explicit convertible change avoids depending on that representation.',
        'premise_changes': [], 'statement_changes': [], 'import_changes': [],
        'preservation_metadata_review': {
            'archive_manifest_sha256': MANIFEST_SHA, 'archive_reported_sha256': ARCHIVE_SHA,
            'archive_size_stat_checked': manifest['archive']['bytes'],
            'archive_payload_opened_or_rehashed_by_this_review': False,
            'before_after_inventory_bytes_equal': True,
            'inventory_sha256': manifest['inventory_before']['sha256'],
            'generation_counts': dict(counts), 'external_files': 1764,
            'member_count': 24629, 'regular_bytes_reported_and_inventory_sum': regular_bytes,
            'source_and_dependencies_match_failed_generation_metadata': True,
            'reported_stream_readback_and_completeness_checks_source_reviewed': True,
            'scope': 'Source review of preserve.py and metadata/hash/count/collection consistency; trusts recorded archive streaming readback, not an independent reread or completed-success audit.',
        },
        'source_and_metadata_pins': {str(path): digest for path, digest in sorted(READS.items())},
        'remaining_checks': ['Independent source review of the proposed explicit-change repair.',
                             'Only root may apply a reviewed proof-only change, prepare a fresh source map and schedule a new compile/kernel attempt.',
                             'No conclusion about uncompiled modules after position 1714 or full Main correspondence follows.'],
        'source_modified': False, 'source_map_created': False, 'compiler_executed': False,
        'coqdep_executed': False, 'kernel_executed': False, 'proof_lock_acquired': False,
        'actual_build_or_prefix_read': False, 'completed_success_audit_performed': False,
        'proof_acceptance': False, 'execution_authorization': False, 'ready': False, 'full_port_complete': False,
    }
    ref = save('review.json', (json.dumps(report, indent=2, sort_keys=True) + '\n').encode())
    print(json.dumps({'report': ref, 'patch': patch_ref, 'original_sha256': original_sha,
                      'proposed_source_sha256': report['proposed_in_memory_source_sha256']}))


if __name__ == '__main__':
    main()
