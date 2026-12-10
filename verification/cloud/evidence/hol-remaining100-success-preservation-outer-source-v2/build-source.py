"""Additive source-only correction; preserve the entire original frozen packet."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'hol-remaining100-success-preservation-source-v1';HERE=E/'hol-remaining100-success-preservation-outer-source-v2'
original=(OLD/'launcher.py').read_bytes()
assert hashlib.sha256(original).hexdigest()=='ea37634964a0a406836d83ec84a75b75407656fae549d01e1a01d8d84450f9bf'
source=original.decode()
changes=[("SELF = HERE / 'launcher.py'", "SELF = E / 'hol-remaining100-success-preservation-outer-source-v2/launcher.py'"),
 ("REVIEW = C / 'hol-remaining100-success-preservation-outer-root-disposition-v1.json'", "REVIEW = C / 'hol-remaining100-success-preservation-outer-root-disposition-v2.json'"),
 ('    launcher_identity = process_identity(os.getpid(), h)\n    transcript', '    launcher_identity = None\n    transcript'),
 ("    try:\n        launch = {'schema':", "    try:\n        launcher_identity = process_identity(os.getpid(), h)\n        launch = {'schema':"),
 ("'started_utc':started,'finished_utc':utc(),'launcher_pid':os.getpid(),'launcher_identity':launcher_identity,",
  "'started_utc':started,'finished_utc':utc(),'launcher_pid':os.getpid(),"),
 ("    outcome['control_pids']=[os.getpid()]", "    if launcher_identity is not None: outcome['launcher_identity']=launcher_identity\n    outcome['control_pids']=[os.getpid()]")]
for old,new in changes:assert source.count(old)==1,old;source=source.replace(old,new)
ast.parse(source)
with (HERE/'launcher.py').open('x') as f:f.write(source)
with (HERE/'delta.diff').open('x') as f:f.writelines(difflib.unified_diff(original.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'launcher.py'),tofile=str(HERE/'launcher.py')))
with (HERE/'source-finding.json').open('x') as f:
 json.dump({'schema':'hol_remaining100_success_preservation_outer_source_finding_v1','prior_source':{'path':str(OLD/'launcher.py'),'sha256':hashlib.sha256(original).hexdigest()},
 'blocking':True,'finding':'After exclusive OUT.mkdir, launcher process identity was read before the try; a read refusal could escape without a durable failed envelope.',
 'runtime_exercised':False,'prior_source_unchanged':True,'scope':'source control flow only','proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'outer_sha256':hashlib.sha256(source.encode()).hexdigest(),'runtime_executed':False},sort_keys=True))
