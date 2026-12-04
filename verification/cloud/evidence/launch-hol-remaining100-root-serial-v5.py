"""One root scheduling gate for later stopped jobs, then the unchanged HOL V5.

No predecessor is accepted and no proof recipe changes. This gate owns only
the additional serial scheduling observations not covered by frozen V5.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence'
PROMOTION = EVIDENCE / 'persistent-string-promotion-actual-launch-v2'
PREFIX = EVIDENCE / 'failed-main-prefix1713-preparation-actual-v1'
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v2')
LAUNCHER = EVIDENCE / 'launch-hol-remaining100-actual-v5.py'
LAUNCHER_SHA = '0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


require(sys.flags.isolated and sys.flags.optimize == 0 and sys.dont_write_bytecode,
        'isolated unoptimized Python -I -B required')
blocked = {'PYTHONPATH', 'PYTHONHOME', 'PYTHONSTARTUP', 'PYTHONOPTIMIZE',
           'COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM', 'GLIBC_TUNABLES'}
active = sorted(key for key, value in os.environ.items()
                if value and (key in blocked or key.startswith(('LD_', 'DYLD_'))))
require(not active, 'unsupported runtime override names: ' + ','.join(active))
support = EVIDENCE / 'launch-persistent-string-promotion-actual-v4.py'
require(sha(support) == '708420dc7a07a29ebb5c5a17572b568b4a525f24eef7815d25c9ec5975ad6c0e', 'changed scheduling support')
# Its module top level defines helpers only; main is guarded and not run.
helpers = runpy.run_path(str(support), run_name='root_serial_observation_only')
snapshot_module, linux_job = helpers['load_helpers']()
snapshot = snapshot_module.Snapshot()
snapshot.file(support, '708420dc7a07a29ebb5c5a17572b568b4a525f24eef7815d25c9ec5975ad6c0e')
snapshot.file(LAUNCHER, LAUNCHER_SHA)
snapshot.file(Path(__file__))
review = snapshot.json(CLOUD / 'hol-remaining100-root-outer-launch-review-v5.json',
                       '109967e9e31109cccf65f3ef224af3388c5383e88ccceb434052ecfc8c663f09')
require(review['source_review_passed'] is True and review['actual_launch_authorized_conditionally'] is True,
        'wrong root launch disposition')
require(review['proof_acceptance'] is False and review['full_port_complete'] is False, 'wrong acceptance scope')

pc = snapshot.json(PROMOTION / 'outer-session-collection.json', 'a7ca1cd08ba3c68286cd046aca17b444a4113cb7ff5ee61b855a019e1de68c67')
po = snapshot.json(PROMOTION / 'outer-outcome.json', '9c050f0d930ad6ef937c7861f6f36d7b4dd988da0943bc1ca2d65a419fa54bfd')
result = snapshot.json(BUILD / 'partial-extension-result.json', '21ad8d5432585aceb5e1e5144aa145bc51c016eb4353be29d280565745125a9e')
absence = snapshot.json(PROMOTION / 'failed-all-groups-absence.json', 'e2a2dbc243e9d478524d99f6b0ef0dd19d55d2cf32bee336575fb7d97f6d0cfd')
archive = snapshot.json(EVIDENCE / 'persistent-string-promotion-failure-v2/archive-manifest.json',
                        '8d8b0b683783700225e3c663a587a65a2c2eaedf1a5632b5859fc1264c328d3d')
preserved = snapshot.json(EVIDENCE / 'persistent-string-promotion-generation2-preservation-collection-v1.json',
                          '8c866fa446342a982e07160e7c664a89bd78d8996dc5552cff96e365fc804c90')
require(type(pc['session_id']) is int and pc['session_id'] == 84318 and
        type(pc['tool_result']['exit_code']) is int and pc['tool_result']['exit_code'] == 1,
        'new promotion outer failure not collected')
require(snapshot_module.same_json(snapshot_module.strict_json_loads(pc['tool_result']['output']), po), 'new promotion collection mismatch')
require(po['outer_exit_code'] == po['producer_exit_code'] == 1 and po['status'] == 'producer_failed', 'new promotion failure differs')
require(po['expected_request_sha256'] == '6e58dc6ba460f6b4997e54a045a6d812771580b93c1c471a4d54f77059d29a91', 'new promotion request differs')
require(result['status'] == 'not_passed' and len(result['commands']) == 40 and
        all(row['label'] != 'recursive_kernel' for row in result['commands']), 'new promotion command boundary differs')
require(archive['schema'] == 'persistent_string_promotion_failed_generation_preservation_v2' and
        archive['outer_session'] == 84318 and archive['outer_exit_code'] == 1 and
        archive['successful_markers'] == 614 and archive['fresh_compiles'] == 37 and archive['original_partial_reuse'] == 577 and
        archive['whole_generation_preserved'] is True and archive['originals_unchanged'] is True and
        archive['kernel_executed'] is False and archive['usable_as_origin'] is False, 'new promotion archive boundary differs')
require(preserved['terminal']['arguments']['session_id'] == 63652 and
        type(preserved['terminal']['tool_result']['exit_code']) is int and preserved['terminal']['tool_result']['exit_code'] == 0,
        'archive terminal not collected')
snapshot.file(archive['archive']['path'], 'f42bbd25422841096da160e7987ddbdc1fd121202081f573684d28f882b812c8')
require(absence['schema'] == 'persistent_string_promotion_failed_all_groups_absence_v2' and len(absence['leaders']) == 40,
        'new promotion leader history incomplete')
leaders = []
for index, (row, command) in enumerate(zip(absence['leaders'], result['commands'])):
    require(row['receipt'] == command['receipt'] and row['receipt_sha256'] == command['receipt_sha256'], 'new promotion receipt chain differs')
    receipt = snapshot.json(row['receipt'], row['receipt_sha256'])
    require(snapshot_module.same_json(receipt['leader'], row['leader']), 'new promotion leader differs')
    require(type(receipt['exit_code']) is int and receipt['exit_code'] == (0 if index < 39 else 1), 'new promotion receipt exit differs')
    require(receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False, 'new promotion acceptance claimed')
    leaders.append(receipt['leader'])
require(result['commands'][-1]['label'] == 'compile_AguaLArenaTypedNamePersistentOps', 'new failed module differs')

fc = snapshot.json(PREFIX / 'outer-session-collection.json', '2d3f34a84a66ceda09187c818ebae969d0e6719658cb277ab9cfa9472b21bb66')
fo = snapshot.json(PREFIX / 'outer-outcome.json', 'e1da73d020fc7b8181bd1c306abe25d9b9485883440e7a7220aa5ed3660b6ffa')
fa = snapshot.json(PREFIX / 'post-terminal-group-absence.json', '05b8e3694edf33d48cc5e7e34cf12a7b1a8f8492535e8f82df0997654feb9e06')
fd = snapshot.json(PREFIX / 'root-failure-observation.json', '65e2d9a51bd5f9924f023ad3c6f9281cb326df9548ca27b2c41042fc0d1a6502')
require(type(fc['session_id']) is int and fc['session_id'] == 21440 and
        type(fc['tool_result']['exit_code']) is int and fc['tool_result']['exit_code'] == 1 and
        snapshot_module.same_json(snapshot_module.strict_json_loads(fc['tool_result']['output']), fo), 'prefix terminal differs')
require(fo['outer_exit_code'] == 1 and fo['actual_proof_execution'] is False and
        fd['build_directory_created'] is False and fd['usable_as_origin'] is False and fd['actual_kernel_certificate'] is False,
        'prefix failure boundary differs')
fr = snapshot.json(fa['receipt']['path'], 'ee60a93ea6d9bb571462c3d29f579043ece40759ac69f2d5d07e2504a7e6b55f')
require(snapshot_module.same_json(fr['leader'], fa['leader']), 'prefix leader differs')
for report, expected_count, reported_leaders in ((absence, 174, leaders), (fa, 168, [fr['leader']])):
    require(report['members'] == report['errors'] == report['disappeared'] == [] and len(report['observations']) == expected_count,
            'recorded absence incomplete')
    seen = set()
    groups = {leader['pgrp'] for leader in reported_leaders}
    for row in report['observations']:
        parsed = helpers['parse_proc_stat'](row['raw_stat'], row['pid'])
        require(snapshot_module.same_json(row, {key: parsed[key] for key in row}), 'recorded raw fields differ')
        require(row['pid'] not in seen and row['pgrp'] not in groups, 'recorded duplicate or member')
        seen.add(row['pid'])
leaders.append(fr['leader'])
for record in (pc, po, result, absence, archive, preserved, fc, fo, fa, fd, fr):
    require(record['proof_acceptance'] is False and record['full_port_complete'] is False, 'predecessor acceptance claimed')
memory = linux_job.memory_sample()
disk = shutil.disk_usage('/workspace').free
require(memory['effective_headroom_bytes'] >= 8 * 2**30 and disk >= 4 * 2**30, 'root scheduling resource admission failed')
bindings = snapshot.finish()
try:
    scan = helpers['scan_groups'](leaders)
except Exception as error:
    failure = {'schema': 'hol_remaining100_additional_root_serial_scan_refusal_v1',
               'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'error': str(error), 'failed_scan': getattr(error, 'scan_report', None),
               'producer_started': False, 'proof_acceptance': False, 'full_port_complete': False}
    with (EVIDENCE / 'hol-remaining100-additional-root-scan-refusal-v1.json').open('x') as stream:
        json.dump(failure, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())
    raise
record = {'schema': 'hol_remaining100_additional_root_serial_admission_v1',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'checked_inputs': snapshot.files, 'terminal_observations': bindings,
          'collected_predecessor_sessions': [21440, 84318], 'collected_preservation_session': 63652,
          'groups': len({leader['pgrp'] for leader in leaders}), 'fresh_group_scan': scan,
          'memory': memory, 'disk_free_bytes': disk, 'active_override_names': active,
          'launcher': {'path': str(LAUNCHER), 'sha256': LAUNCHER_SHA},
          'scope': 'Additional serial scheduling only; exact failures remain unaccepted. Frozen V5 runs its own full preflight.',
          'proof_acceptance': False, 'full_port_complete': False}
with (EVIDENCE / 'hol-remaining100-additional-root-admission-v1.json').open('x') as stream:
    json.dump(record, stream, indent=2, sort_keys=True, allow_nan=False)
    stream.write('\n'); stream.flush(); os.fsync(stream.fileno())
os.execv(sys.executable, [sys.executable, '-I', '-B', str(LAUNCHER)])
