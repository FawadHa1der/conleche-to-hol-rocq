"""Freeze this review's exact owned files; no actual input/payload reads."""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).absolute().parents[4]
BASE='verification/cloud/evidence/hol-remaining100-success-preservation-actual-independent-v1'
REPORT='verification/cloud/hol-remaining100-success-preservation-actual-independent-review-v1.json'
names=[REPORT,*[BASE+'/'+name for name in ('review_metadata.py','freeze_review.py','REVIEW.md','checks.json','input-pins.json','tool-collection.json',
       'failure-01/review_metadata.py','failure-01/failure.json','failure-01/tool-collection.json',
       'retained-job/admission.json','retained-job/command.log','retained-job/final-memory.json','retained-job/receipt.json','retained-job/request.json','retained-job/samples.jsonl')]]
files={}
for name in names:
    path=ROOT/name
    if path.is_symlink():raise ValueError('unexpected review symlink')
    raw=path.read_bytes();files[name]={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
if files[REPORT]['sha256']!='453855ef4a26a153a5b8d3b7266000d8414f359ff0d31b37b0cfea706f0c6e62':raise ValueError('actual review changed')
report=json.loads((ROOT/REPORT).read_bytes())
for original,row in report['new_job_metadata_copies'].items():
    name=str(Path(row['path']).relative_to(ROOT))
    if files[name]!={'bytes':row['bytes'],'sha256':row['sha256']}:raise ValueError('retained job copy differs')
flags={'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
def write(name,value):
    raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    with (ROOT/name).open('xb')as stream:stream.write(raw)
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
manifest=write(BASE+'/manifest.json',{'schema':'hol_success_preservation_actual_independent_manifest_v1','files':files,
    'actual_input_references':BASE+'/input-pins.json','archive_payload_included':False,**flags})
freeze=write(BASE+'/freeze.json',{'schema':'hol_success_preservation_actual_independent_freeze_v1',
    'manifest':{'path':BASE+'/manifest.json',**manifest},'files':len(files),'actual_review':{'path':REPORT,**files[REPORT]},
    'original_external_job_metadata_copies':6,'actual_input_files':98,'failed_reviewer_attempts_preserved':1,**flags})
print(json.dumps({'report':files[REPORT],'manifest':manifest,'freeze':freeze,'owned_files':len(files),
    'actual_input_files':98,'job_metadata_copies':6,'archive_decoded':False,**flags},sort_keys=True))
