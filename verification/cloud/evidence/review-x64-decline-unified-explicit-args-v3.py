#!/usr/bin/env python3
"""Independent source-only review; never run compilers or inspect a live job."""
import sys
sys.dont_write_bytecode = True
import copy
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/x64-decline-unified-repair-v3'
OUT = C / 'x64-decline-unified-explicit-args-independent-source-review-v3.json'
inputs = {}

def fail(*args, **kwargs):
    raise AssertionError('proof process or lock forbidden in source review')

subprocess.Popen = fail
os.system = fail
fcntl.flock = fail

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def pin(path, expected=None):
    path = Path(path)
    actual = sha(path)
    if expected is not None:
        need(actual == expected, 'hash differs: ' + str(path))
    inputs[str(path)] = actual
    return actual

def read(path):
    pin(path)
    return json.loads(Path(path).read_bytes())

pin(E / 'manifest.json', 'fefda17734fec45e8467d33ca9d3c2bedd3af3ff6985aadcd2aeb9c68b95ad3c')
manifest = read(E / 'manifest.json')
for path, expected in manifest['files'].items():
    pin(ROOT / path, expected)
pin(C / 'rocq_dependencies.py', 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c')
pin(C / 'rocq_extend.py', 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa')
pin(C / 'review_rocq_extension_v3.py', '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281')
sys.path.insert(0, str(C))
import rocq_dependencies as deps
import rocq_extend as extend
import review_rocq_extension_v3 as reviewed
import linux_job
linux_job.run = fail
extend.run = fail
extend.fresh.run = fail

before = (E / 'before-X64DeclineUnified.v').read_text()
after = (ROOT / 'rocq/X64DeclineUnified.v').read_text()
pin(ROOT / 'rocq/X64DeclineUnified.v', 'c8bfc30986a75abaafc11d7351b3957cd509a18f79003bf6937655e9fcbecc0d')
need(after == (E / 'after-X64DeclineUnified.v').read_text(), 'snapshot differs')
old = 'pose proof (readonly_interp_frame ReadOnlyInstruction Next) as Framed.'
new = 'pose proof (@readonly_interp_frame (imageLabels loadBias) successor i (machine s) Q ReadOnlyInstruction Next) as Framed.'
need(before.count(old) == 1 and after == before.replace(old, new), 'not exact single application change')
proofs = re.compile(r'\bProof\..*?\bQed\.', re.S)
bp, ap = proofs.findall(before), proofs.findall(after)
need(len(bp) == len(ap) == 22, 'proof count differs')
need([i + 1 for i, (b, a) in enumerate(zip(bp, ap)) if b != a] == [16], 'wrong proof changed')
need(proofs.sub('<PROOF>', before) == proofs.sub('<PROOF>', after), 'nonproof bytes changed')
headers = re.compile(r'^(?:Lemma|Theorem)\s+(\w+)\b(.*?)\bProof\.', re.M | re.S)
need(headers.findall(before) == headers.findall(after) and len(headers.findall(after)) == 22, 'headers differ')
need('Set Implicit Arguments.' in after and
     'Lemma readonly_interp_frame labels successor i d Q : ReadOnly i ->' in after,
     'reviewed declaration/context differs')
need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', after), 'unsafe declaration')

plan = read(C / 'x64-decline-unified-linux-dependencies-v3.json')
pins = read(C / 'x64-decline-unified-linux-source-pins-v3.json')
oldplan = read(C / 'x64-decline-unified-linux-dependencies-v2.json')
oldpins = read(C / 'x64-decline-unified-linux-source-pins-v2.json')
expected_plan = copy.deepcopy(oldplan)
expected_plan['modules']['X64DeclineUnified']['sha256'] = sha(ROOT / 'rocq/X64DeclineUnified.v')
need(plan == expected_plan == deps.plan(['X64DeclineUnified']), 'source dependency map changed')
need(pins == dict(oldpins, X64DeclineUnified=expected_plan['modules']['X64DeclineUnified']['sha256']), 'other pins changed')
need(pins == {n: r['sha256'] for n, r in plan['modules'].items()}, 'incomplete pins')
need(len(plan['modules']) == 8 and sum(len(r['imports']) for r in plan['modules'].values()) == 21, 'closure size differs')
for name, row in plan['modules'].items():
    pin(ROOT / row['path'], row['sha256'])
    need(deps.imports(ROOT / row['path']) == row['imports'], 'imports differ: ' + name)
extend.validate_plan(plan)

candidate = read(C / 'x64-decline-unified-launch-candidate-v3.json')
prior = read(C / 'x64-decline-unified-root-launch-plan-v3.json')
need(sha(C / 'x64-decline-unified-root-launch-plan-v3.json') == candidate['prior_root_launch_sha256'], 'prior launch anchor differs')
request = candidate['expected_request']
expected_request = copy.deepcopy(prior['expected_request'])
expected_argv = list(prior['command_argv'])
for flag, value in (
    ('--plan', 'verification/cloud/x64-decline-unified-linux-dependencies-v3.json'),
    ('--source-pins', 'verification/cloud/x64-decline-unified-linux-source-pins-v3.json'),
    ('--build', '/workspace/.proof-native/linux-x64-decline-unified-v3')):
    expected_request[flag[2:].replace('-', '_')] = value
    expected_argv[expected_argv.index(flag) + 1] = value
need(request == expected_request and candidate['command_argv'] == expected_argv, 'launch changed beyond new plan/pins/build')
need(reviewed.parse_launch_argv(candidate['command_argv'], False) == request, 'frozen launch parser differs')
need(digest((json.dumps(request, indent=2, sort_keys=True) + '\n').encode()) == candidate['expected_request_sha256'], 'request serialization anchor differs')
need({k: request[k] for k in ('compile_rss_gib', 'compile_seconds', 'audit_rss_gib', 'audit_seconds', 'reserve_gib')} ==
     {'compile_rss_gib': 2.0, 'compile_seconds': 300.0, 'audit_rss_gib': 2.0, 'audit_seconds': 1800.0, 'reserve_gib': 7.0}, 'resource policy differs')
need(candidate['driver_sha256'] == sha(C / 'rocq_extend.py'), 'driver differs')
need(candidate['plan_sha256'] == sha(C / 'x64-decline-unified-linux-dependencies-v3.json') and
     candidate['source_pins_sha256'] == sha(C / 'x64-decline-unified-linux-source-pins-v3.json'), 'launch control anchors differ')
for key in ('proof_acceptance', 'full_port_complete', 'actual_job_started'):
    need(candidate[key] is False, 'candidate has unsupported claim')

# Source-only comparison to the already reviewed original 54-module closure.
# Do not call verify_origin or scan the toolchain inventory during this review.
origin_result_path = Path(request['origin_kernel_result'])
pin(origin_result_path, request['origin_kernel_result_sha256'])
pin(origin_result_path.parent / 'identity.json', request['origin_identity_sha256'])
origin_result = read(origin_result_path)
origin_plan = read(origin_result_path.parent / 'source-plan.json')
need(origin_result['source_modules_built'] == len(origin_plan['modules']) == 54, 'original closure size differs')
source_rows = {n: {'source_sha256': r['sha256'], 'imports': r['imports']} for n, r in origin_plan['modules'].items()}
reuse = extend.select_reuse(source_rows, plan)
need(reuse == {'X64Words', 'X64', 'X64Parse', 'X64Layout', 'X64Proofs', 'X64Abi'}, 'source reuse subset differs')
fresh = [n for n in plan['order'] if n not in reuse]
need(fresh == ['X64DeclineBytes', 'X64DeclineUnified'], 'fresh compile set differs')
need(candidate['expected_reuse'] == len(reuse) == 6 and candidate['expected_compile'] == len(fresh) == 2, 'launch counts differ')

failure_manifest = C / 'evidence/x64-decline-unified-failure-v2/manifest.json'
pin(failure_manifest, candidate['failed_v2_preservation_manifest_sha256'])
failure = read(failure_manifest)
archive = ROOT / failure['archive']
pin(archive, candidate['failed_v2_archive_sha256'])
need(failure['archive_sha256'] == candidate['failed_v2_archive_sha256'], 'archive anchor differs')
with tarfile.open(archive, 'r:gz') as tar:
    files = {m.name: m for m in tar if m.isfile()}
    need(set(files) == set(failure['files']), 'archive file set differs')
    for name, info in failure['files'].items():
        raw = tar.extractfile(files[name]).read()
        need(len(raw) == info['bytes'] and digest(raw) == info['sha256'], 'archive member differs: ' + name)
    need(tar.extractfile(files['build/X64DeclineUnified.v']).read().decode() == before, 'failed staged source differs')
    log_names = [n for n, info in failure['files'].items() if info['sha256'] == failure['failure_log_sha256']]
    need(len(log_names) == 1, 'failure log missing or ambiguous')
    failure_log = tar.extractfile(files[log_names[0]]).read().decode()
    need('line 212' in failure_log and 'ReadOnlyInstruction' in failure_log and 'string -> word' in failure_log, 'failure diagnostic differs')

for path, expected in inputs.items():
    need(sha(path) == expected, 'input changed during review: ' + path)
report = {
    'schema': 'x64_unified_explicit_argument_independent_source_review_v3',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/runner_review',
    'status': 'narrow_source_application_repair_and_launch_map_cleared_pending_root_scheduled_execution',
    'review_script_sha256': sha(__file__),
    'source_sha256': sha(ROOT / 'rocq/X64DeclineUnified.v'),
    'launch_candidate_sha256': sha(C / 'x64-decline-unified-launch-candidate-v3.json'),
    'expected_request_sha256': candidate['expected_request_sha256'],
    'all22_headers_and_nonproof_bytes_unchanged': True,
    'only_changed_proof_ordinal': 16,
    'explicit_arguments': [
        ['labels', 'imageLabels loadBias', 'string -> word'],
        ['successor', 'successor', 'word'],
        ['i', 'i', 'instruction'],
        ['d', 'machine s', 'data'],
        ['Q', 'Q', 'state -> Prop'],
        ['ReadOnly i', 'ReadOnlyInstruction', 'existing first premise'],
        ['All Q (interp ...)', 'Next', 'existing unfolded step premise']],
    'diagnosis': 'The observed error supplied ReadOnlyInstruction to the explicit labels parameter. @ supplies all five declared parameters in order, then the same two premise proofs. After unfolding unifiedStep/unifiedExecute and rewriting Fetch, Next has the required interpreter postcondition. No new premise, conclusion, instruction or memory model is introduced.',
    'module_count': 8, 'import_edges': 21,
    'source_reuse_candidates_from_original54': sorted(reuse),
    'must_compile_fresh': fresh,
    'required_recursive_kernel_command_suffix': ['-silent', '-o', '-R', '.', 'ConLeche', 'ConLeche.X64DeclineUnified'],
    'resources': {'compile_rss_gib': 2, 'compile_seconds': 300, 'kernel_rss_gib': 2, 'kernel_seconds': 1800, 'reserve_gib': 7},
    'failed_archive_members_independently_rehashed': len(failure['files']),
    'inputs_sha256': inputs,
    'limitations': [
        'Source and launch review only; no compiler elaboration, coqdep, kernel or actual full-origin/toolchain inventory audit was run.',
        'The same frozen d68 driver must strictly verify the original passed54 origin before reusing any of the six objects. Failed extensions are not origins.',
        'Fresh Bytes and Unified compilation plus whole eight-module recursive kernel and completed evidence review remain required.',
        'Later unexecuted proof tactics may still fail; modeled current-memory read-only decline does not establish hardware, ELF loading, whole-checker or full-port correctness.'],
    'proof_tools_launched': False, 'proof_lock_acquired': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
with OUT.open('x') as handle:
    json.dump(report, handle, indent=2, sort_keys=True)
    handle.write('\n')
    handle.flush()
    os.fsync(handle.fileno())
OUT.chmod(0o444)
print(json.dumps({'report': str(OUT), 'sha256': sha(OUT), 'source_sha256': report['source_sha256'], 'status': report['status']}))
