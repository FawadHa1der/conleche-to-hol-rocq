"""Read-only complete prefix preparation verification; no proof commands."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import sys

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
B = Path('/workspace/.proof-native/worker-count-decision-prefix1713-v2')
OUT = C/'evidence/failed-main-prefix1713-preparation-audit-v2'
PRODUCER_SHA = 'e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae'
COMMON_SHA = 'f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79'
REQUEST_SHA = '278153641309837694d78234fd1ddf05f44a6b18e1755cd66304db1534ad850e'
PREFLIGHT_SHA = '041e4bea37285949b6b4683b678798f023bf6a320e6e8947fcf9b3d72757c022'

def require(value, message):
    if not value: raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

require(sys.flags.isolated and sys.flags.optimize == 0 and sys.dont_write_bytecode, 'Python flags')
require(str(Path(sys.executable).resolve()) == '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12', 'Python path')
require(sha(sys.executable) == 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7', 'Python bytes')
for name,value in os.environ.items():
    require(not value or not (name in ('PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or name.startswith(('LD_','DYLD_'))), 'active override: '+name)
require(sha(C/'rocq_failed_main_prefix_common_v3.py') == COMMON_SHA, 'common bytes')
require(sha(C/'rocq_failed_main_prefix_v3.py') == PRODUCER_SHA, 'producer bytes')
require(not os.path.lexists(OUT), 'fresh report directory required')
sys.path.insert(0, str(C))
import rocq_failed_main_prefix_common_v3 as common

prepared, audit = common.verify_prepared(B, REQUEST_SHA, PREFLIGHT_SHA, PRODUCER_SHA)
info = prepared['info']
require(len(info['modules']) == 1713 and prepared['preflight']['module_count'] == 1713, 'prefix count')
require(prepared['request']['environment_sha256'] == '8c0d5b5c9e0c840e1db81fcf430e2f8370def70b0ff9e0e49f4fdad70a5013fa', 'environment anchor')
audit.recheck(); common.code_guard(); audit.check_bindings()
OUT.mkdir()
def save(name, data):
    path=OUT/name
    with path.open('x') as stream:
        json.dump(data,stream,indent=2,sort_keys=True,allow_nan=False);stream.write('\n');stream.flush();os.fsync(stream.fileno())
    return {'path':str(path),'sha256':sha(path)}
metadata=save('verified-metadata.json',audit.metadata)
artifacts=save('verified-artifacts.json',audit.artifacts)
report={'schema':'failed_main_prefix1713_complete_preparation_audit_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'complete_preparation_verified_no_kernel_execution','build':str(B),'request_sha256':REQUEST_SHA,'preflight_sha256':PREFLIGHT_SHA,
    'producer_sha256':PRODUCER_SHA,'common_sha256':COMMON_SHA,'module_count':1713,'boundary':info['boundary'],
    'environment_sha256':prepared['request']['environment_sha256'],'verified_metadata':metadata,'verified_artifacts':artifacts,
    'metadata_count':len(audit.metadata),'artifact_count':len(audit.artifacts),'complete_origin_reconstruction_copy_lineages_and_snapshot_membership_checked':True,
    'actual_dependency_compiler_or_kernel_commands':0,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
audit.recheck();common.code_guard();audit.check_bindings()
ref=save('report.json',report)
print(json.dumps(ref,sort_keys=True))
