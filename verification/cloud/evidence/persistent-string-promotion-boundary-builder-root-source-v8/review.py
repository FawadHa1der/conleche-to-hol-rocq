"""Narrow root review of final MAT8 bytes; never calls prepare/materialize."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v8';checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,(str(p),digest,h)
 assert str(p)not in checked or checked[str(p)]==digest;checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(read(p,h))
def sn(t):return next(n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
assert sys.flags.isolated and sys.dont_write_bytecode and len(sys.argv)==2
pp=C/'persistent-string-promotion-boundary-builder-independent-source-review-v8.json'
peer=doc(pp,sys.argv[1]);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['reviewer']!='root' and all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
for p,h in peer['checked_files'].items():read(p,h)
draftp=H/'materialize_boundary.draft02.py';finalp=H/'materialize_boundary.py'
draft=read(draftp,'d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae').decode()
final=read(finalp,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71').decode()
a,b=ast.parse(draft),ast.parse(final);an,bn=sn(a),sn(b);old,new=ast.literal_eval(an.value),ast.literal_eval(bn.value)
assert set(old)==set(new) and {k for k in old if old[k]!=new[k]}=={'source_root','source_peer'}
assert old['source_root'][1]is old['source_peer'][1]is None
assert new['source_root']==(str(C/'persistent-string-promotion-recovery-root-source-review-v13.json'),'19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c')
assert new['source_peer']==(str(C/'persistent-string-promotion-recovery-independent-source-review-v13.json'),'6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968')
assert draft.replace(ast.get_source_segment(draft,an),ast.get_source_segment(final,bn),1)==final
a.body.remove(an);b.body.remove(bn);assert ast.dump(a)==ast.dump(b)
for tag in ('source_root','source_peer'):
 p,h=new[tag];record=doc(p,h)
 assert record['source_review_passed']is True and record['blocking_findings']==[]
 assert record['checked_files'][str(draftp)]==checked[str(draftp)]
 for key in ('plan','guard','outer','helper','source_migration','prepared_context','prepared_context_root','prepared_context_peer'):
  path,sha=new[key];assert record['checked_files'].get(path)==sha;read(path,sha)
 assert record['proof_acceptance']is record['full_port_complete']is False
fin=doc(H/'source-finalization.json')
assert fin['only_source_root_and_source_peer_sha_literals_changed']is fin['all_function_bytes_unchanged']is True
assert fin['source']=={'path':str(finalp),'sha256':checked[str(finalp)]}
assert fin['draft']=={'path':str(draftp),'sha256':checked[str(draftp)]}
terminal=doc(H/'finalization-tool-return.json')
assert terminal['result']['exit_code']==0 and terminal['result']['chunk_id']=='55bb3b'
output=json.loads(terminal['result']['output'])
assert output['finalized_source']==fin['source'] and output['actual_prepare_performed']is False
read(H/'finalize-source.py','b1f2a3ca5e0cac7dedef0e9f03599724926a019ecb82149fba8f9a9264801093')
read(Path(__file__))
record={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v8','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(finalp),'sha256':checked[str(finalp)]},'frozen_draft':{'path':str(draftp),'sha256':checked[str(draftp)]},'independent_source_review':{'path':str(pp),'sha256':sys.argv[1]},'only_changed_source_refs':['source_root','source_peer'],'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'output_generation':'persistent-string-promotion-boundary-bindings-v10','actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'only_two_review_hashes_changed':True,'actual_runtime_performed':False,'full_port_complete':False},sort_keys=True))
