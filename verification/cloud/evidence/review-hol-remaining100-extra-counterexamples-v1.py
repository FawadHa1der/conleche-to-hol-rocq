"""Additional duplicate-JSON and full fake-pipeline evidence; no real tools."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/hol-remaining100-independent-source-v1'
sys.path.insert(0, str(CLOUD))
def deny(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn'):
        raise RuntimeError('process forbidden')
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)) and '/workspace/.proof-native' in os.fsdecode(args[0]):
        raise RuntimeError('live proof/native/prefix read forbidden')
sys.addaudithook(deny)
import test_hol_remaining100_v1 as f
import hol_remaining100_evidence_v1 as e
from hol_remaining100_snapshot_v1 import Snapshot
import review_hol_remaining100_v1 as audit

reports = []
for filename, key, bad in [('samples.jsonl', 'elapsed_seconds', 9000),
                           ('admission.json', 'host_available_bytes', 0),
                           ('final-memory.json', 'host_available_bytes', 0)]:
    obj = f.ReceiptTests('test_valid_receipt'); obj.setUp()
    try:
        a, entry, receipt = obj.fixture()
        p = a / filename
        p.write_text('{' + json.dumps(key) + ':' + json.dumps(bad) + ',' + p.read_text()[1:])
        receipt['evidence_files'][filename] = f.sha(p)
        f.js(a / 'receipt.json', receipt); entry['receipt_sha256'] = f.sha(a / 'receipt.json')
        caught = None
        try:
            snapshot = Snapshot(); e.verify_command(snapshot, entry); snapshot.finish()
        except Exception as error:
            caught = {'class': type(error).__name__, 'message': str(error)}
        name = 'duplicate_' + filename.replace('.', '_')
        target = DEST / 'counterexamples' / name
        shutil.copytree(obj.root, target)
        reports.append({'attack': name, 'accepted': caught is None, 'exception': caught,
                        'fixture': str(target.relative_to(ROOT))})
    finally:
        obj.tearDown()

for attack in ('receipt_boolean_exit', 'request_duplicate_schema'):
    obj = f.CompletedPipelineTests('test_complete_fictional_pipeline'); obj.setUp()
    patches = []
    try:
        cloud, build, dest, patches = obj.fixture()
        receipt_path = dest / 'attempt0/receipt.json'; receipt = json.loads(receipt_path.read_text())
        if attack == 'receipt_boolean_exit':
            receipt['exit_code'] = False
        else:
            request_path = dest / 'attempt0/request.json'
            request_path.write_text('{"schema":999,' + request_path.read_text()[1:])
            receipt['evidence_files']['request.json'] = f.sha(request_path)
        f.js(receipt_path, receipt)
        result_path = build / 'remaining100-result.json'; result = json.loads(result_path.read_text())
        result['commands'][0]['receipt_sha256'] = f.sha(receipt_path); f.js(result_path, result)
        for p in patches: p.start()
        caught = None; actual = None
        try:
            actual = audit.verify(build, dest)
        except Exception as error:
            caught = {'class': type(error).__name__, 'message': str(error)}
        for p in reversed(patches): p.stop()
        patches = []
        target = DEST / 'counterexamples' / ('completed_' + attack)
        shutil.copytree(obj.root, target)
        if actual is not None:
            (target / 'fictional-accepted-review.json').write_text(json.dumps(actual, indent=2, sort_keys=True) + '\n')
        reports.append({'attack': 'completed_' + attack, 'accepted': actual is not None,
                        'reported_status': actual['status'] if actual else None, 'exception': caught,
                        'fixture': str(target.relative_to(ROOT)),
                        'fixture_limit': 'Original source, predecessor and recipe inputs are fake callbacks as in author full-auditor fixture; actual receipt/resource/state/final-observer code executes.'})
    finally:
        for p in reversed(patches): p.stop()
        obj.tearDown()

out = DEST / 'extra-counterexamples.json'
out.write_text(json.dumps({'schema': 'hol_remaining100_extra_fake_counterexamples_v1', 'cases': reports,
    'actual_proof_native_or_prefix_paths_read': False, 'process_or_proof_lock_executed': False,
    'proof_acceptance': False, 'full_port_complete': False}, indent=2, sort_keys=True) + '\n')
print(json.dumps({'cases': [{'attack': x['attack'], 'accepted': x['accepted']} for x in reports]}, indent=2))
