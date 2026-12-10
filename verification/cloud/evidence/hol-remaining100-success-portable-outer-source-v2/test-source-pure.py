"""Narrow source-only successor conservation and fictional disposition regression."""
import ast,datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v2')
source=(H/'launcher.py').read_bytes();tree=ast.parse(source);ns={'Path':Path}
nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef)and n.name in ('require','validate_disposition')]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure outer source>','exec'),ns)
template=json.loads((H/'root-disposition-template.json').read_bytes());assert len(template)==12 and len(template['checked_files'])==10
now=datetime.datetime(2030,1,1,tzinfo=datetime.timezone.utc);peer={'path':'/fictional/review.json','sha256':'a'*64}
value=json.loads(json.dumps(template));value.update(issued_utc=now.isoformat(),source_review_passed=True,blocking_findings=[],independent_source_review=peer,one_shot=True,serial_slot_assigned=True,no_intervening_actual_jobs_since_pinned_history=True)
value['checked_files'][peer['path']]=peer['sha256'];peer_bytes=json.dumps({'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}).encode()
def file_bytes(p,d):
    assert str(p)==peer['path']and d==peer['sha256'];return peer_bytes
h={'timestamp':datetime.datetime.fromisoformat,'strict_json':json.loads,'file_bytes':file_bytes}
digest=hashlib.sha256(source).hexdigest();validate=ns['validate_disposition'];pins=validate(value,digest,h,now);assert len(pins)==9
cases=[{'name':'complete ten-pin successor template plus fictional peer','accepted':True}]
for p in pins:
    changed=json.loads(json.dumps(value));del changed['checked_files'][p]
    try:validate(changed,digest,h,now)
    except ValueError as exc:assert str(exc)=='source disposition pins differ'
    else:raise AssertionError('missing required pin accepted '+p)
    cases.append({'name':'missing required pin '+p,'accepted':False})
old_self=str(H.parent/'hol-remaining100-success-portable-outer-source-v1/launcher.py');changed=json.loads(json.dumps(value));del changed['checked_files'][old_self];validate(changed,digest,h,now)
cases.append({'name':'nine required successor pins sufficient; preserved old SELF is supplemental','accepted':True})
try:validate(template,digest,h,now)
except ValueError as exc:assert str(exc)=='root source review'
else:raise AssertionError('inert template accepted')
cases.append({'name':'inert template refused','accepted':False})
assert len(cases)==12
result={'schema':'hol_remaining100_success_portable_outer_source_pure_results_v2','total':12,'positive':2,'refusal':10,'cases':cases,'only_selected_pure_definitions_executed':True,'actual_record_reads':False,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'source-pure-results.json').open('xb')as f:f.write((json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in result.items()if k!='cases'}))
