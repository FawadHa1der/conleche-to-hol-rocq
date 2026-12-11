"""Root review of eight constants; all physical capture predicates conserved."""
import ast,datetime,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';pins={}
def raw(path,sha=None):
 path=str(path);b=Path(path).read_bytes();h=hashlib.sha256(b).hexdigest();assert sha is None or h==sha,path;pins[path]=h;return b
def doc(path,sha=None):return json.loads(raw(path,sha))
def byref(v):return doc(v['path'],v['sha256'])
candidate=doc(C/'persistent-string-promotion-boundary-preparation-source-candidate-v5.json')
peerpath=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v5.json';peer=doc(peerpath,'4bcbd3f79f3e790588939a1df47cbe8eb1218878eb1604b79d94e5be173d2413')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['source']==candidate['source']
assert candidate['source']['sha256']=='17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e'
for value in (candidate,peer):
 for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert value[k]is False
manifest=byref(candidate['manifest']);byref(candidate['freeze'])
for mapping in (manifest['checked_files'],peer['checked_files']):
 for path,sha in mapping.items():raw(path,sha)
previous=doc(C/'persistent-string-promotion-boundary-preparation-root-source-review-v4.json','fbfd750c4fc44c675dbfe2861b5b15f5c335aa4f10c2316f81978d47b70da0d7')
assert previous['source_review_passed']is True and previous['exact_loader_to_main_arguments_verified']is True
oldraw=raw(previous['source']['path'],previous['source']['sha256']);newraw=raw(candidate['source']['path'],candidate['source']['sha256'])
expected={'SELF':"E/'persistent-string-promotion-boundary-preparation-source-v5/prepare.py'",'ATTEMPT':"E/'persistent-string-promotion-boundary-preparation-v6'",'REQUEST':"C/'persistent-string-promotion-boundary-preparation-root-disposition-v6.json'",'RUNNER_REVIEW':"C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json'",'BINDING':"E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'",'BINDING_SHA':repr('6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad'),'EXPECTED_FILES':'4406','EXPECTED_BYTES':'1447178310'}
def split(data):
 chosen={};rest=[]
 for n in ast.parse(data).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected:
   assert n.targets[0].id not in chosen;chosen[n.targets[0].id]=n.value
  else:rest.append(ast.dump(n,include_attributes=False))
 assert set(chosen)==set(expected);return chosen,rest
old,oldrest=split(oldraw);new,newrest=split(newraw);assert oldrest==newrest
for name,text in expected.items():assert ast.dump(new[name],include_attributes=False)==ast.dump(ast.parse(text,mode='eval').body,include_attributes=False)
command=byref(candidate['command_template']);prior_command=byref(previous['command_template']);argv=command['argv']
assert len(argv)==9 and argv[:5]==prior_command['argv'][:5] and argv[5]==candidate['source']['path'] and argv[6]==argv[7]==candidate['source']['sha256'] and argv[-1]is None
assert command['root_request_path']==str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v6.json')
def shape(text):return ast.dump(ast.parse(text).body[0].targets[0],include_attributes=False)
wanted={shape('p,h=value'),shape('sys.argv=value')};nodes=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and len(n.targets)==1 and ast.dump(n.targets[0],include_attributes=False)in wanted];assert len(nodes)==2
ns={'sys':types.SimpleNamespace(argv=['-c',*argv[5:8],'0'*64])};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure exact loader arguments>','exec'),ns)
assert ns['sys'].argv==[argv[5],argv[6],'0'*64]
template=byref(candidate['root_request_template']);assert len(template)==10 and template['issued_utc']is None and template['source']==candidate['source'] and template['binding']==candidate['binding']
assert template['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json'),'sha256':None}
assert template['materializer']['sha256']=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037' and template['materializer_root_source_review']['sha256']=='da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72'
raw(template['materializer']['path'],template['materializer']['sha256']);byref(template['materializer_root_source_review'])
terminal=byref(candidate['terminal_contract']);oldterminal=doc(E/'persistent-string-promotion-boundary-preparation-source-v4/terminal-collection-contract.json','b7dd5f9d73f3877d5432995b8cba9e0648c1eeabea8c46300a832b8685c29696')
assert {k for k in terminal if terminal[k]!=oldterminal[k]}=={'collection_path','outcome_path'}
assert terminal['collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json') and terminal['outcome_path']==str(E/'persistent-string-promotion-boundary-preparation-v6/outcome.json')
selection=doc(C/'persistent-string-promotion-boundary-selection-root-draft-review-v5.json','16d70cc3d701e5c0ee2285a2afb46299a0647ef87fbdd2a23fb41f3fe3d20b77')
assert selection['binding']==candidate['binding'] and selection['input_count']==4406 and selection['total_input_bytes_stat_only']==1447178310
doc(C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json','33aa5807ab3a1ad92c9fb84f636f38efd9d4a0a17410ea7d48e860da4f63413f');raw(__file__)
record=dict(schema='persistent_string_promotion_boundary_preparation_root_source_review_v5',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_review_passed=True,blocking_findings=[],source=candidate['source'],command_template=candidate['command_template'],independent_source_review={'path':str(peerpath),'sha256':pins[str(peerpath)]},checked_files=dict(sorted(pins.items())),expected_input_count=4406,expected_input_bytes=1447178310,all_25_definitions_and_other_module_AST_unchanged=True,changed_assignments=sorted(expected),exact_loader_to_main_arguments_verified=True,all_writers_must_be_quiescent_during_actual_reads=True,ancestor_identity_checks_unchanged=True,actual_full_preparation_accepted=False,actual_capture_performed=False,compiler_launch_authorized=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json'
with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'checked_source_files':len(pins),'full_port_complete':False},sort_keys=True))
