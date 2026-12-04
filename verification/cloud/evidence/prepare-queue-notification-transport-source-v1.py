#!/usr/bin/env python3
"""Freeze the additive physical helper; source-only, no proof tools."""
import datetime
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True


def forbidden(*args, **kwargs):
    raise RuntimeError('source freeze forbids processes and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
OUT = CLOUD / 'evidence/queue-notification-transport-source-v1'
SOURCE = ROOT / 'rocq/SourceSchedulerQueueActorNotificationTransport.v'
EXPECTED = 'a0237fba4df8a26c016d847faf9855742ef193a7e1e722737438bfacb652f8c6'
checked = {}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def pin(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    target = path.resolve(strict=True)
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))
    need(any(path.is_relative_to(base) for base in allowed) and
         any(target.is_relative_to(base) for base in allowed), 'outside source-only roots')
    need(path.is_file() and not path.is_symlink(), 'nonordinary source input')
    got = sha(path)
    need(expected is None or got == expected, 'source hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)]['sha256'] == got, 'source changed')
    checked[str(path)] = {'sha256':got, 'realpath':str(target)}
    return path


def write(path, value):
    data = value if isinstance(value, bytes) else (json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    with path.open('xb') as stream:
        stream.write(data)
    path.chmod(0o444)


need(not OUT.exists(), 'immutable output already exists')
pin(SOURCE, EXPECTED)
source = SOURCE.read_text()
imports = sorted(re.search(r'From ConLeche Require Import\s+([\s\S]*?)\.',source).group(1).split())
direct = {str(SOURCE): EXPECTED}
for name in imports:
    path = pin(ROOT / 'rocq' / (name+'.v'))
    direct[str(path)] = sha(path)
for name, expected in (
    ('WORKER_REFINED_NOTIFICATION_DESIGN_V1.md','7b1dc1bb9e5947da7c59c5c82530a60a5a2a0467b6551a73a75f35b3efcf8d26'),
    ('worker-refined-notification-independent-source-design-review-v1.json','6b6c0b046e5ffb5fb7784f9fd5f3725467aec01cec39d0cf4d0d400e7e30ddda'),
    ('worker-refined-queue-count-linux-dependencies-v1.json','2d617283d0547eb447e31c58162bfce9f43021ac32f5345e70a408be79e2e127'),
    ('worker-refined-queue-count-linux-source-pins-v1.json','79ef28f74e94c76712ef728bb9ffa67a002993b45755a4bbb779162a97d2c5a2'),
    ('name-physical-reflag-linux-dependencies-v1.json','5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78'),
    ('name-physical-reflag-linux-source-pins-v1.json','33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668')):
    path = pin(CLOUD / name, expected)
    direct[str(path)] = expected
inventory = pin(CLOUD / 'evidence/worker-refined-notification-design-v1/before-inventory.json',
    'fca0110fdfd9f375f4465620384a393643d846eb203e6446a6521b0408568732')
preserved = json.loads(inventory.read_bytes())
need(len(preserved) == 2348, 'preserved input inventory count differs')
for entry in preserved:
    path = pin(entry['path'], entry['sha256'])
    need(str(path.resolve()) == entry['realpath'] and path.stat().st_size == entry['bytes'], 'preserved input identity differs')
scanner = pin(ROOT / 'verification/check_rocq_tokens.py')
spec = importlib.util.spec_from_file_location('notification_source_tokens',scanner)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
need(module.forbidden_tokens(source) == [], 'forbidden lexical token')
need(len(re.findall(r'\bProof\.',source)) == len(re.findall(r'\bQed\.',source)) == 22, 'proof delimiter count differs')
plain = re.sub(r'\(\*[\s\S]*?\*\)', '', source)
stack = []
for char in plain:
    if char in '([':
        stack.append(char)
    elif char in ')]':
        need(bool(stack) and stack.pop() == {')':'(',']':'['}[char], 'source delimiter mismatch')
need(not stack, 'unclosed source delimiter')
statements = []
for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',source):
    text = match.group()
    statements.append({'name':match.group(1),'line':source[:match.start()].count('\n')+1,
        'statement':text,'sha256':hashlib.sha256(text.encode()).hexdigest()})
need(len(statements) == 22, 'statement count differs')
pin(Path(__file__))
for path, item in checked.items():
    need(sha(path) == item['sha256'] and str(Path(path).resolve(strict=True)) == item['realpath'], 'input changed during freeze')
OUT.mkdir()
write(OUT / SOURCE.name, SOURCE.read_bytes())
write(OUT / 'statement-anchors.json', statements)
write(OUT / 'direct-inputs-sha256.json',direct)
preparation = {
    'schema':'queue_notification_transport_source_preparation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'author':'/root/obligation_audit/queue_count_peer',
    'source':str(SOURCE),'source_sha256':EXPECTED,
    'source_lines':180,'statement_count':22,'direct_imports':imports,
    'parent_source_review_received':True,
    'parent_review_scope':'Parent independently read all22 proofs and RB.valid/quiet, IM.actual, RX.one and sync; no source-scope blocker reported before freeze. Separate receipt remains parent-owned.',
    'lexical_forbidden_token_check_pass':True,'delimiter_check_pass':True,
    'preserved_inventory':str(inventory),'preserved_inventory_sha256':sha(inventory),
    'preserved_inventory_entries_checked':2348,
    'all_inputs_rehashed_before_and_after':len(checked),
    'script_sha256':sha(Path(__file__)),'scanner_sha256':sha(scanner),
    'scope':'Actual physical wake/notify_all queue rebase, exact field frames, all-actor Acquiring preservation, tree-only and finite support. No selected Returned actor or AM.Valid premise; no new Step, provider, Main or worker control.',
    'proof_tools_executed':False,'coqdep_executed':False,'proof_lock_acquired':False,
    'active_Main_or_actual_prefix_accessed':False,'prior_source_or_evidence_modified':False,
    'new_source_map_generated':False,'ordinary_elaboration_checked':False,
    'kernel_checked':False,'ready':False,'proof_acceptance':False,'full_port_complete':False,
}
write(OUT / 'source-preparation.json',preparation)
manifest = {'schema':'queue_notification_transport_source_manifest_v1',
    'files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in sorted(OUT.iterdir())},
    'source_sha256':EXPECTED,'proof_acceptance':False,'full_port_complete':False}
write(OUT / 'manifest.json',manifest)
Path(__file__).chmod(0o444)
print(json.dumps({'preparation_sha256':sha(OUT/'source-preparation.json'),
    'manifest_sha256':sha(OUT/'manifest.json'),'files_rehashed':len(checked)},indent=2))
