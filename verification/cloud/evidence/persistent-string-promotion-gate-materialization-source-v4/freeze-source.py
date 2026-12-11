"""Freeze only completed writer source and bounded source/metadata evidence."""
import hashlib,json,datetime
from pathlib import Path
H=Path(__file__).parent;C=H.parents[1];checked={}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in('.json','.py','.md');s=digest(p);assert h is None or h==s,str(p);checked[str(p)]=s;return p.read_bytes()
def write(name,d):
 p=H/name
 with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
 return {'path':str(p),'sha256':digest(p),'bytes':p.stat().st_size}
for name,key in [('source-generation.json','checked_source_files'),('generator-test-results.json','checked_source_files'),('candidate-test-results.json','checked_source_files')]:
 value=json.loads(read(H/name))
 for p,h in value[key].items():read(p,h)
for p in sorted(H.iterdir()):
 if p.is_file():read(p)
assert checked[str(H/'materialize.py')]=='0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546'
assert json.loads((H/'generator-test-results.json').read_bytes())['check_count']==62
assert json.loads((H/'candidate-test-results.json').read_bytes())['check_count']==55
sources={name:{'path':str(H/name),'sha256':checked[str(H/name)]}for name in ['materialize.py','command-template.json','root-request-template.json','terminal-collection-contract.json','guard-command-template.json','source-generation.json','source-parameters.resolved.json']}
manifest=write('manifest.json',{'schema':'promotion_gate_writer_v4_source_manifest_v1','checked_files':dict(sorted(checked.items())),'file_count':len(checked),'file_sizes':{p:Path(p).stat().st_size for p in sorted(checked)},'total_bytes':sum(Path(p).stat().st_size for p in checked),'selected_sources':sources,'source_only':True,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=write('freeze.json',{'schema':'promotion_gate_writer_v4_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'source':sources['materialize.py'],'templates':{k:v for k,v in sources.items()if 'template'in k or 'contract'in k},'generator_checks':62,'concrete_source_checks':55,'root_source_review':{'path':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json'),'sha256':None},'independent_source_review':{'path':str(C/'persistent-string-promotion-gate-materialization-independent-source-review-v4.json'),'sha256':None},'source_review_clearance_claimed':False,'generation_call_correction':'The first invocation supplied a relative config path and was rejected by the source-only path guard before output; the absolute-path invocation passed with identical generator bytes.','actual_prepare_materialize_capture_scan_gate_job_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'status':'source_frozen','manifest':manifest,'freeze':freeze,'sources':sources,'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
