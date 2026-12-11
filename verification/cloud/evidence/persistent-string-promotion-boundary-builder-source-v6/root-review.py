"""Root review of exact two-descriptor finalization; no boundary preparation."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/persistent-string-promotion-boundary-builder-source-v6';checked={}
def raw(p,h=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s,(str(p),s,h);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def node(t):return next(n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
assert len(sys.argv)==2
peerpath=C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json';peer=doc(peerpath,sys.argv[1]);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
before=raw(H/'materialize_boundary.draft.py','2c476048b5e84120214aa21608492c830ac6825fdab7fee5c2eafd1c473033ac').decode();after=raw(H/'materialize_boundary.py','ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode()
a,b=ast.parse(before),ast.parse(after);an,bn=node(a),node(b);am,bm=ast.literal_eval(an.value),ast.literal_eval(bn.value)
assert {k for k in am if am[k]!=bm[k]}=={'source_root','source_peer'} and set(am)==set(bm)
expected={'source_root':'2715da491368975dfe92512047001e04139edc2a455e5986dc9739f014976494','source_peer':'46e4fafe4c6dda7b1cef2d9685076e8e7da788787141bb7814884c1dfc682c18'}
for k,h in expected.items():assert am[k][1]is None and bm[k]==(am[k][0],h)
for p,h in bm.values():raw(p,h)
root=doc(*bm['source_root']);sp=doc(*bm['source_peer']);assert root['source_review_passed']is sp['source_review_passed']is True and root['independent_source_review']=={'path':bm['source_peer'][0],'sha256':bm['source_peer'][1]}
for x in (root,sp):assert x['execution_authorization']is x['proof_acceptance']is x['full_port_complete']is False
assert before.replace(ast.get_source_segment(before,an),'<SOURCES>',1)==after.replace(ast.get_source_segment(after,bn),'<SOURCES>',1)
a.body.remove(an);b.body.remove(bn);assert ast.dump(a)==ast.dump(b)
finalization=doc(H/'source-finalization.json');assert finalization['issuer']=='root' and finalization['only_source_root_and_source_peer_sha_literals_changed']is finalization['all_function_bytes_unchanged']is True
assert finalization['source']=={'path':str(H/'materialize_boundary.py'),'sha256':checked[str(H/'materialize_boundary.py')]}
assert finalization['actual_prepare_performed']is finalization['actual_gate_issued']is finalization['proof_acceptance']is finalization['full_port_complete']is False
call=doc(H/'finalize-tool-return.json');assert call['tool']=='exec_command' and call['tool_result']['chunk_id']=='eb3c40' and call['tool_result']['exit_code']==0 and 'session_id'not in call['tool_result']
result=json.loads(call['tool_result']['output']);assert result['finalized_source']==finalization['source'] and result['actual_prepare_performed']is result['full_port_complete']is False
request=doc(H/'finalize-command-request.json');assert request['cmd']==call['arguments']['cmd'] and request['cwd']==str(R) and request['argv'][-2:]==list(expected.values())
raw(Path(__file__))
record={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'independent_source_review':{'path':str(peerpath),'sha256':sys.argv[1]},'source':finalization['source'],'frozen_draft':finalization['draft'],'only_changed_source_refs':['source_root','source_peer'],'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'output_generation':'persistent-string-promotion-boundary-bindings-v6','actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_prepare_performed':False,'full_port_complete':False}))
