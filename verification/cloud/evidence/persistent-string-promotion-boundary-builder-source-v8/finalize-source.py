"""Future root-invoked two-pin source finalization. Does not prepare a boundary or issue a gate."""
import ast,datetime,hashlib,json,re,sys
from pathlib import Path
H=Path(__file__).parent;DRAFT=H/'materialize_boundary.draft02.py'
DRAFT_SHA='d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae'
def raw(p,h):
 b=Path(p).read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);return b
def doc(p,h):return json.loads(raw(p,h))
def sources_node(tree):return next(n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
def finalize(root_sha,peer_sha):
 assert all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for h in (root_sha,peer_sha))
 source=raw(DRAFT,DRAFT_SHA).decode();old=ast.parse(source);node=sources_node(old);sources=ast.literal_eval(node.value)
 assert [k for k,v in sources.items()if v[1]is None]==['source_root','source_peer']
 root_path=sources['source_root'][0];peer_path=sources['source_peer'][0]
 root=doc(root_path,root_sha);peer=doc(peer_path,peer_sha)
 assert root['schema']=='persistent_string_promotion_recovery_root_source_review_v13' and root['issuer']=='root'
 assert peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13' and peer['reviewer']!='root' and type(peer['reviewer'])is str and peer['reviewer'].strip()
 assert root['independent_source_review']=={'path':peer_path,'sha256':peer_sha}
 for record in (root,peer):
  assert record['source_review_passed']is True and record['blocking_findings']==[]
  assert all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
  assert record['checked_files'].get(str(DRAFT))==DRAFT_SHA
  for key in ('plan','guard','outer','helper','source_migration'):
   p,h=sources[key];assert record['checked_files'].get(p)==h;raw(p,h)
 sources['source_root']=(root_path,root_sha);sources['source_peer']=(peer_path,peer_sha)
 replacement='SOURCES = '+repr(sources);result=source.replace(ast.get_source_segment(source,node),replacement,1)
 new=ast.parse(result);old_sources=ast.literal_eval(node.value);new_node=sources_node(new)
 assert {k for k in sources if sources[k]!=old_sources[k]}=={'source_root','source_peer'}
 old.body.remove(node);new.body.remove(new_node);assert ast.dump(old)==ast.dump(new),'only two SOURCES pins may change'
 p=H/'materialize_boundary.py'
 with p.open('x')as f:f.write(result)
 digest=hashlib.sha256(result.encode()).hexdigest()
 record={'schema':'promotion_boundary_materializer_v8_two_review_pin_finalization_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'draft':{'path':str(DRAFT),'sha256':DRAFT_SHA},'source':{'path':str(p),'sha256':digest},'source_root_review':{'path':root_path,'sha256':root_sha},'source_peer_review':{'path':peer_path,'sha256':peer_sha},'only_source_root_and_source_peer_sha_literals_changed':True,'all_function_bytes_unchanged':True,'actual_prepare_performed':False,'actual_gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'source-finalization.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
 return record['source']
if __name__=='__main__':
 assert len(sys.argv)==3
 print(json.dumps({'finalized_source':finalize(*sys.argv[1:]),'actual_prepare_performed':False,'full_port_complete':False}))
