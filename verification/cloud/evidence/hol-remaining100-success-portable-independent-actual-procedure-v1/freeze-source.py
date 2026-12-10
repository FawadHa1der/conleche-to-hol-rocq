"""Freeze reviewed procedure source and fictional checks; never import or run the actual driver."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'hol-remaining100-success-portable-independent-actual-procedure-v1'
def sha(b):return hashlib.sha256(b).hexdigest()
def save(path,value):
 with path.open('x') as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
def ref(path):return {'path':str(path),'sha256':sha(path.read_bytes())}
pins={
 str(E/'hol-remaining100-success-portable-source-v2/worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'):'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780',
 str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'):'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(C/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
 str(E/'hol-remaining100-success-portable-root-launch-v2/verify-root-metadata-v1.py'):'b573a14e25a4e6b008a05d78cd5390de6136707dfd175e602da6d0d8f8410f42',
 str(C/'hol-remaining100-success-portable-outer-independent-source-review-v2.json'):'91c51b57b455a61e2f5ba784e21018b1d50ddd3da3d44c8ee4693dc91e1c7ef5',
}
for p,d in pins.items():assert sha(Path(p).read_bytes())==d
for name in ('PROCEDURE.md','checks.py','review-actual.py','test-pure.py','pure-results.json','pure-tool-collection.json','source-peer-inspection.json','freeze-source.py'):
 p=P/name;b=p.read_bytes();pins[str(p)]=sha(b)
 if name.endswith('.py'):compile(ast.parse(b),str(p),'exec')
result=json.loads((P/'pure-results.json').read_bytes());assert result['total']==40 and result['counts']=={'positive':5,'refusal':35}
collection=json.loads((P/'pure-tool-collection.json').read_bytes());assert collection['tool_result']['exit_code']==0 and collection['tool_result']['chunk_id']=='4c33e3'
peer=json.loads((P/'source-peer-inspection.json').read_bytes());assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['checks_sha256']==pins[str(P/'checks.py')] and peer['driver_sha256']==pins[str(P/'review-actual.py')]
driver=ast.parse((P/'review-actual.py').read_bytes())
assert ast.unparse(driver.body[-1].test)=="__name__ == '__main__'"
assert all(n.name not in ('subprocess','tarfile','zlib','gzip','resource') for node in driver.body if isinstance(node,ast.Import) for n in node.names)
manifest={'schema':'hol_success_portable_independent_actual_procedure_source_manifest_v1','checked_files':pins,'file_count':len(pins),
 'fictional_source_cases':40,'actual_driver_executed':False,'actual_artifacts_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',manifest)
freeze={'schema':'hol_success_portable_independent_actual_procedure_source_freeze_v1','source':ref(P/'review-actual.py'),'pure_checks':ref(P/'checks.py'),
 'manifest':ref(P/'manifest.json'),'fictional_source_cases':40,'actual_driver_executed':False,'actual_artifacts_read':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
for p,d in pins.items():assert sha(Path(p).read_bytes())==d
print(json.dumps({'source':ref(P/'review-actual.py'),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'source_cases':40,'actual_driver_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
