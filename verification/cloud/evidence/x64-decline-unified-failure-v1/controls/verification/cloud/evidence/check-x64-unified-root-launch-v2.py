#!/usr/bin/env python3
"""Pure launch-schema check. No execution or completed-result audit."""
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
sys.path.insert(0, str(C))
def blocked(*args, **kwargs):
    raise RuntimeError('No process, proof lock, or completed-result audit permitted')
subprocess.Popen = blocked
fcntl.flock = blocked
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(condition, why):
    if not condition:
        raise RuntimeError(why)

verifier_sha = '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281'
launch_sha = '064fe571e36af6493c3a0dca5289db7d0ffdc24c8fa14354469f905d7d39fcf0'
launch_path = C / 'x64-decline-unified-root-launch-plan-v2.json'
need(sha(C / 'review_rocq_extension_v3.py') == verifier_sha, 'verifier hash')
need(sha(launch_path) == launch_sha, 'launch hash')
import review_rocq_extension_v3 as v
v.full.linux_job.run = blocked
v.full.main = blocked
v.partial.main = blocked
v.full.verify_origin = blocked
v.partial.verify_origin = blocked
v.verify_completed_extension = blocked
plan = v.strict_json(launch_path.read_text())
parsed = v.parse_launch_argv(plan['command_argv'], False)
need(parsed == plan['outer_request_expected'], 'parsed request differs')
encoded = (json.dumps(parsed, sort_keys=True, indent=2) + '\n').encode()
need(hashlib.sha256(encoded).hexdigest() == plan['outer_request_expected_sha256'] ==
     'a8a8eb8fb1af52b10df558f2589e08c8db971ab2d8098a60d96888ef960a2e30', 'request digest')
build = Path(parsed['build'])
need(not build.exists() and not build.is_symlink(), 'fresh destination is not absent')

# check_launch is intended for a completed build and insists every path exists.
# Keep the real destination absent: only its path resolution is supplied as a
# synthetic pure value. Every other path uses the unchanged strict resolver.
original_path_arg = v.path_arg
def synthetic_destination(value, audit=None):
    if value == str(build):
        return build
    return original_path_arg(value, audit)
v.path_arg = synthetic_destination
identity = {
    'driver_sha256': plan['driver_sha256'],
    'plan_sha256': plan['plan_sha256'],
    'source_pins_sha256': plan['source_pins_sha256'],
    'origin_kernel_result_sha256': plan['origin_result_sha256'],
    'origin_identity_sha256': plan['origin_identity_sha256'],
}
audit = v.Audit()
got = v.check_launch(audit, launch_path, launch_sha, False, parsed, identity)
need(got == {'path': str(launch_path), 'sha256': launch_sha}, 'launch check return')
negative_checks = []
for field in identity:
    changed = dict(identity)
    changed[field] = '0' * 64
    try:
        v.check_launch(v.Audit(), launch_path, launch_sha, False, parsed, changed)
    except RuntimeError:
        negative_checks.append('reject mismatched ' + field)
    else:
        raise RuntimeError('did not reject mismatched identity: ' + field)
changed = dict(parsed)
changed['compile_rss_gib'] = 3
try:
    v.check_launch(v.Audit(), launch_path, launch_sha, False, changed, identity)
except RuntimeError:
    negative_checks.append('reject changed actual compile cap')
else:
    raise RuntimeError('did not reject changed cap')
old = json.loads((C / 'x64-decline-unified-launch-candidate-v1.json').read_text())
try:
    v.parse_launch_argv(old['command_argv'], False)
except RuntimeError:
    negative_checks.append('reject preserved absolute-interpreter candidate under v3 launch schema')
else:
    raise RuntimeError('old launch unexpectedly matches v3 schema')

guard = plan['python_resolution_guard']
found = shutil.which(guard['command_token'])
need(found == guard['required_which'], 'current PATH Python selection')
need(str(Path(found).resolve(strict=True)) == guard['required_resolved_path'], 'Python canonical path')
need(sha(found) == guard['required_sha256'], 'Python bytes')
for name, digest in plan['reviewed_controls_sha256'].items():
    need(sha(C / name) == digest, 'changed control: ' + name)
source_plan = json.loads((C / 'x64-decline-unified-linux-dependencies-v1.json').read_text())
for name, digest in plan['source_pins'].items():
    need(sha(ROOT / source_plan['modules'][name]['path']) == digest, 'changed source: ' + name)
audit.recheck()
need(sha(launch_path) == launch_sha and sha(C / 'review_rocq_extension_v3.py') == verifier_sha, 'frozen files changed')
need(not build.exists() and not build.is_symlink(), 'destination changed')
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/obligation_audit',
    'status': 'root_launch_v2_schema_and_source_linkage_checked_without_execution',
    'launch_plan_sha256': launch_sha,
    'verifier_sha256': verifier_sha,
    'review_script_sha256': sha(__file__),
    'parse_launch_argv_passed': True,
    'check_launch_synthetic_request_identity_passed': True,
    'synthetic_exception': 'Only path_arg for the future absent build directory returned its exact absolute path; no directory was created. All other paths used the real strict resolver. No actual request/result/identity evidence was read.',
    'negative_checks': negative_checks,
    'python_resolution_and_hash_guard_currently_passes': True,
    'exact_eight_source_pins_and_controls_unchanged': True,
    'outer_request_expected_sha256': plan['outer_request_expected_sha256'],
    'original_candidate_preserved_and_unexecuted': True,
    'future_actual_audit_required': True,
    'proof_jobs_launched': 0,
    'proof_lock_acquired': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
out = C / 'x64-decline-unified-root-launch-v2-independent-preflight.json'
with out.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'review': str(out), 'sha256': sha(out), 'launch_sha256': launch_sha, 'negative_checks': len(negative_checks)}))
