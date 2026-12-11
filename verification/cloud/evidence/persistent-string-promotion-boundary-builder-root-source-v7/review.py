"""Root MAT7 source and exact two-review finalization check; no preparation."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v7';checked={}
def raw(p,h=None):
    p=Path(p);s=p.lstat();assert p.is_absolute() and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1
    b=p.read_bytes();a=p.lstat();assert all(getattr(a,k)==getattr(s,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
    d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def node(s):return next(n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
assert len(sys.argv)==2 and sys.argv[1]=='aee31fc0a3bb8f63c88936a1618fcae4a9aa0612081b8b27ecbbed911765a4da'
peerpath=C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json';peer=doc(peerpath,sys.argv[1]);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
before=raw(H/'materialize_boundary.draft.py','86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7').decode();after=raw(H/'materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode()
an,bn=node(before),node(after);am,bm=ast.literal_eval(an.value),ast.literal_eval(bn.value)
assert {k for k in am if am[k]!=bm[k]}=={'source_root','source_peer'} and set(am)==set(bm)
expected={'source_root':'275c1fe996106d273148aab408657874820355b7af953af25e5982dd7cabf6b6','source_peer':'ff016ad88ab986accb09ba7dd21b7ee880de882b3ff6eba0739c16cbb0a16398'}
for k,h in expected.items():assert am[k][1]is None and bm[k]==(am[k][0],h)
for p,h in bm.values():raw(p,h)
root=doc(*bm['source_root']);sp=doc(*bm['source_peer']);assert root['source_review_passed']is sp['source_review_passed']is True and root['independent_source_review']=={'path':bm['source_peer'][0],'sha256':bm['source_peer'][1]}
for x in (root,sp):assert x['execution_authorization']is x['proof_acceptance']is x['full_port_complete']is False
assert before.replace(ast.get_source_segment(before,an),'<SOURCES>',1)==after.replace(ast.get_source_segment(after,bn),'<SOURCES>',1)
assert defs(before)==defs(after) and len(defs(after))==31
baseline=raw(E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py','ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode()
conservation=doc(H/'conservation.json');base_node=node(baseline)
reconstructed=baseline.replace(ast.get_source_segment(baseline,base_node),ast.get_source_segment(before,an),1)
assert len(conservation['exact_replacements'])==12
for a,b in conservation['exact_replacements'].items():assert reconstructed.count(a)==1;reconstructed=reconstructed.replace(a,b)
assert reconstructed==before
old_defs,new_defs=defs(baseline),defs(before)
assert set(old_defs)==set(new_defs) and {k for k in old_defs if old_defs[k]!=new_defs[k]}=={'Memory','prepare','retained_pure_functions','source_closure'}
assert hashlib.sha256(new_defs['Memory'].encode()).hexdigest()=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192'
assert "history={'schema':'persistent_string_promotion_post_disposition_history_v12'" in new_defs['prepare']
assert "h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'])" in new_defs['prepare']
assert "legacy['v12_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance)" in new_defs['prepare']
finalization=doc(H/'source-finalization.json','c97ba6d31e5f43b7336f6e9aa5bdf99d738c80305d8d74c639b1e35c61aed3d2');assert finalization['issuer']=='root' and finalization['only_source_root_and_source_peer_sha_literals_changed']is finalization['all_function_bytes_unchanged']is True
assert finalization['source']=={'path':str(H/'materialize_boundary.py'),'sha256':checked[str(H/'materialize_boundary.py')]}
assert finalization['actual_prepare_performed']is finalization['actual_gate_issued']is finalization['proof_acceptance']is finalization['full_port_complete']is False
call=doc(H/'finalization-tool-return.json','a65f71a779b883dff53c4c3ae4a1ba6bbaefb3d8b4974215057d72fe1281a04a');assert set(call)=={'arguments','result'}
assert call['result']['chunk_id']=='0a0e61' and type(call['result']['exit_code'])is int and call['result']['exit_code']==0 and 'session_id'not in call['result']
assert call['arguments']['cmd']=='PYTHONDONTWRITEBYTECODE=1 python3 verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v7/finalize-source.py '+' '.join(expected.values()) and call['arguments']['workdir']==str(R)
result=json.loads(call['result']['output']);assert result['finalized_source']==finalization['source'] and result['actual_prepare_performed']is result['full_port_complete']is False
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'independent_source_review':{'path':str(peerpath),'sha256':sys.argv[1]},'source':finalization['source'],'frozen_draft':finalization['draft'],'only_changed_source_refs':['source_root','source_peer'],'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'output_generation':'persistent-string-promotion-boundary-bindings-v7','actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_prepare_performed':False,'full_port_complete':False},sort_keys=True))
