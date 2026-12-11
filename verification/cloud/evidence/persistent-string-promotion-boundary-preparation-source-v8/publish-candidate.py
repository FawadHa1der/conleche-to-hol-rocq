"""Publish the conserved inert19-field capture source candidate after freeze."""
import copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
old=C/'persistent-string-promotion-boundary-preparation-source-candidate-v7.json';raw=old.read_bytes();assert hashlib.sha256(raw).hexdigest()=='b18036e5797f5864efcf2f0ceccbc4b355d51693362632bcf08c76b8cf0260de'
previous=json.loads(raw);candidate=copy.deepcopy(previous);assert len(candidate)==19
def ref(p,h=None):
 b=p.read_bytes();assert len(b)<=16*2**20;d=hashlib.sha256(b).hexdigest();assert h is None or d==h;return {'path':str(p),'sha256':d}
gen=json.loads((H/'source-generation.json').read_bytes());accept=json.loads((H/'acceptance/source-generation.json').read_bytes());ctx=json.loads((H/'concrete-source-context.json').read_bytes())
for key in ('source','binding','command_template','root_request_template','terminal_contract','selection_root_review','expected_input_count','expected_input_bytes'):candidate[key]=gen[key]
candidate.update(schema='persistent_string_promotion_boundary_preparation_source_candidate_v8',manifest=ref(H/'manifest.json'),freeze=ref(H/'freeze.json'),acceptance_contract=accept['contract'],acceptance_helper=accept['candidate'],request_issuer=ctx['request_issuer'])
assert set(candidate)==set(previous)and all(candidate[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for v in candidate.values():
 if type(v)is dict:assert set(v)=={'path','sha256'}and ref(Path(v['path']),v['sha256'])==v
path=C/'persistent-string-promotion-boundary-preparation-source-candidate-v8.json';b=(json.dumps(candidate,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with path.open('xb')as f:f.write(b)
print(json.dumps({'candidate':{'path':str(path),'sha256':hashlib.sha256(b).hexdigest()},'field_count':19,'source':candidate['source'],'request_issuer':candidate['request_issuer'],'runtime_actions':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
