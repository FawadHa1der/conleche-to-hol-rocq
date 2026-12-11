"""Root review of narrow collector and writer successors; no actual jobs."""
import ast,datetime,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
def review(kind,version,source_name,peer_sha,old_dir,expected_changes):
 pins={}
 def raw(path,sha=None):
  path=str(path);b=Path(path).read_bytes();h=hashlib.sha256(b).hexdigest();assert sha is None or h==sha,path;pins[path]=h;return b
 def doc(path,sha=None):return json.loads(raw(path,sha))
 def byref(v):return doc(v['path'],v['sha256'])
 candidate=doc(C/f'persistent-string-promotion-{kind}-source-candidate-{version}.json')
 peer_path=C/f'persistent-string-promotion-{kind}-independent-source-review-{version}.json';peer=doc(peer_path,peer_sha)
 assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['source']==candidate['source']
 for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert peer[key]is candidate[key]is False
 manifest=byref(candidate['manifest']);byref(candidate['freeze'])
 for mapping in (manifest['checked_files'],peer['checked_files']):
  for path,sha in mapping.items():raw(path,sha)
 newraw=raw(candidate['source']['path'],candidate['source']['sha256']);oldraw=raw(E/old_dir/source_name)
 old,new=ast.parse(oldraw),ast.parse(newraw)
 def defs(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 before,after=defs(old),defs(new);assert set(before)==set(after)
 changed={k for k in before if ast.dump(before[k],include_attributes=False)!=ast.dump(after[k],include_attributes=False)}
 if kind=='final-absence':
  assert changed=={'validate_prepared'}
  expected={'schema':0,'leaders':0,'controls':0}
  listshape=ast.dump(ast.parse('[35992,46479,72360,87689]',mode='eval').body,include_attributes=False)
  lshape=ast.dump(ast.parse('len(leaders)==351',mode='eval').body,include_attributes=False)
  pshape=ast.dump(ast.parse('len(pids)==33',mode='eval').body,include_attributes=False)
  class Normalize(ast.NodeTransformer):
   def visit_List(self,n):
    if ast.dump(n,include_attributes=False)==listshape:expected['schema']+=1;return ast.copy_location(ast.parse('[72360,87689]',mode='eval').body,n)
    return self.generic_visit(n)
   def visit_Compare(self,n):
    shape=ast.dump(n,include_attributes=False)
    if shape==lshape:expected['leaders']+=1;return ast.copy_location(ast.parse('len(leaders)==236',mode='eval').body,n)
    if shape==pshape:expected['controls']+=1;return ast.copy_location(ast.parse('len(pids)==20',mode='eval').body,n)
    return self.generic_visit(n)
  normalized=Normalize().visit(ast.parse(newraw));assert expected=={'schema':1,'leaders':1,'controls':1}
  assert ast.dump(defs(normalized)['validate_prepared'],include_attributes=False)==ast.dump(before['validate_prepared'],include_attributes=False)
 else:assert changed==set()
 def assignments(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
 olda,newa=assignments(old),assignments(new);assert set(olda)==set(newa)
 changed_assignments={k for k in olda if ast.dump(olda[k],include_attributes=False)!=ast.dump(newa[k],include_attributes=False)}
 assert changed_assignments==set(expected_changes)
 command=byref(candidate['templates']['command-template.json']);argv=command['argv']
 assert len(argv)==9 and argv[5]==candidate['source']['path'] and argv[6]==argv[7]==candidate['source']['sha256'] and argv[-1]is None
 def shape(text):return ast.dump(ast.parse(text).body[0].targets[0],include_attributes=False)
 wanted={shape('p,h = value'),shape('sys.argv = value')}
 nodes=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and len(n.targets)==1 and ast.dump(n.targets[0],include_attributes=False)in wanted];assert len(nodes)==2
 ns={'sys':types.SimpleNamespace(argv=['-c',*argv[5:8],'0'*64])};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact pure loader argv statements>','exec'),ns);assert ns['sys'].argv==[argv[5],argv[6],'0'*64]
 main=defs(ast.parse(newraw))['main'];unpacks=[n for n in ast.walk(main)if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Tuple)and [getattr(x,'id',None)for x in n.targets[0].elts][0:1]==['source_sha']]
 assert len(unpacks)==1;exec(compile(ast.Module(body=unpacks,type_ignores=[]),'<exact pure main argv unpack>','exec'),ns);assert ns['source_sha']==argv[6]
 contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json','9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f')
 oldcontract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json','bbb4da61db607cd8ab762bf3ba01bdfdaafb7d57de108ba237a45c56507c56d6')
 assert {k for k in contract if contract[k]!=oldcontract[k]}=={'tool_terminal_collection_path'}
 assert contract['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json')
 assert contract['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json')
 doc(E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-v2.json','e7058af2298c23bd155c51b48fef6bf7fab27951725acffe9e67890b9736f5da')
 raw(__file__)
 record=dict(schema=f'persistent_string_promotion_{kind.replace("-","_")}_root_source_review_{version}',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
  source_review_passed=True,blocking_findings=[],source=candidate['source'],independent_source_review={'path':str(peer_path),'sha256':peer_sha},checked_files=dict(sorted(pins.items())),
  changed_assignments=sorted(changed_assignments),changed_existing_definitions=sorted(changed),other_existing_definitions_unchanged=True,
  exact_loader_to_main_source_hash_handoff_verified=True,current_acceptance_contract={'path':str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json'),'sha256':'9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f'},
  old_acceptance_contract_is_historical=True,actual_process_scan_performed=False,actual_gate_issued=False,compiler_launch_authorized=False,
  execution_authorization=False,proof_acceptance=False,full_port_complete=False)
 out=C/f'persistent-string-promotion-{kind}-root-source-review-{version}.json'
 with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checked_source_files':len(pins)}
collector=review('final-absence','v4','collector.py','3937809ec612d4834d325779599e14ddb462b4241e0727c8b0309761f3920989','persistent-string-promotion-final-absence-source-v3',
 ['SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','RECOVERY','RECOVERY_SHA'])
writer=review('gate-materialization','v2','materialize.py','31d0ee25f3eed5b6a1b3ebf0597e6338af8567b7762a0d79646abdfedcd93d2d','persistent-string-promotion-gate-materialization-source-v1',
 ['SELF','ATTEMPT','REQUEST','ROOT_REVIEW','CAPSULE','REPORT','PREPARATION_ACCEPTANCE','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION','DEST','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA'])
print(json.dumps({'collector':collector,'writer':writer,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
