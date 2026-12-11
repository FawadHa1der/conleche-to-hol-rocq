"""Root source-only comparison of final capsule issuer and terminal confirmer."""
import argparse,ast,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2';P=H/'issuer-final-v1';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v6';checked={}
def read(p,d=None):
 p=Path(p);assert p.stat().st_size<=16*2**20;raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or d==s,(str(p),d,s);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
m=doc(P/'manifest.json','95f0ab312916369302a261f5077f43dc1acba2246b99b81b83bb2b439680e809');assert len(m['checked_files'])==33
for p,d in m['checked_files'].items():read(p,d)
f=doc(P/'freeze.json','a57f1f01c66652627cade9353b04281fef53fe0fb6c510405bd5c967dd65a656');assert f['manifest']==ref(P/'manifest.json') and f['issuer_literal_changes']==32
peer=doc(a.peer_path,a.peer_sha256);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,d in peer['checked_files'].items():read(p,d)
confirmer_peer_path=E/'persistent-string-promotion-final-boundary-review-confirmer-independent-source-v6/review.json';cp=doc(confirmer_peer_path,'f3e248cc76ca8bcd8e1b2cdd0b4bc09101fbfeb5eab7a5c7c96f6c51a12f0c80');assert cp['source_review_passed']is True and cp['blocking_findings']==[] and cp['checks_count']==70
for p,d in cp['checked_files'].items():read(p,d)
generator=read(H/'build-companions.py','19744edc2a39e4ef689f37ff5c845bdf44484770afc6d68c148900eb3baeafb5');ns={'__name__':'_root_source_only','__file__':str(H/'build-companions.py')};exec(compile(generator,str(H/'build-companions.py'),'exec'),ns)
params=doc(H/'PARAMETERS.resolved.json','9be97759a1f74bb720b46348bfbd5e518bd9cedf129254c4a4f8b82648e049bc');ns['validate_parameters'](params)
generation=doc(H/'source-generation.json');assert generation['parameters']==ref(H/'PARAMETERS.resolved.json') and generation['external_control_descriptors_bound_without_dereferencing']==params['descriptors']
fixed={'issue-capsule.py':'68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536','confirm-boundary.py':'190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7'}
for name,d in fixed.items():
 old=read(ns['OLD']/name,ns['BASELINES'][name]).decode();expected,con=ns['generate_source'](name,old,params);actual=read(O/name,d);candidate=generation['candidate_sources'][name];assert actual==expected.encode()==read(candidate['path'],candidate['sha256']);assert con['literal_count']==(32 if name=='issue-capsule.py'else 7)
 def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert defs(old)==defs(actual.decode()) and len(defs(old))==(6 if name=='issue-capsule.py'else 5)
 assert con['all_other_AST_unchanged']is True
assert f['source']==ref(O/'issue-capsule.py')
records={}
for key,v in params['descriptors'].items():records[key]=doc(v['path'],v['sha256'])
assert params['descriptors']['absence_actual_acceptance']['sha256']=='69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5'
assert params['descriptors']['boundary_source_root_review']['sha256']=='eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec'
assert params['descriptors']['capture_actual_acceptance']['sha256']=='b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a'
assert records['absence_actual_acceptance']['full_actual_collection_verified']is True and records['absence_actual_acceptance']['group_count']==467 and records['absence_actual_acceptance']['control_pid_count']==42
assert records['capture_actual_acceptance']['actual_full_preparation_accepted']is True and records['boundary_source_root_review']['source_review_passed']is True
app=records['boundary_source_root_review']['selected_source_applicability']
for key in ('author_record','independent_review','root_review'):
 v=app[key];assert records['boundary_source_root_review']['checked_files'][v['path']]==v['sha256'];doc(v['path'],v['sha256'])
assert not (C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json').exists()
assert not (E/'persistent-string-promotion-final-boundary-review-v6').exists()
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_launch_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'issuer_source':ref(O/'issue-capsule.py'),'confirmer_source':ref(O/'confirm-boundary.py'),'issuer_independent_review':ref(a.peer_path),'confirmer_independent_review':ref(confirmer_peer_path),'all11_helper_definitions_byte_identical':True,'only32_issuer_and7_confirmer_literals_changed':True,'all_other_ast_conserved':True,'source_review_passed':True,'blocking_findings':[],'capsule_issued':False,'actual_boundary_review_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();out=C/'persistent-string-promotion-final-boundary-review-launch-root-source-review-v6.json';out.open('xb').write(raw);print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
