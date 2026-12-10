"""Root source clearance selects the corrected command, retaining rejection."""
import argparse,ast,datetime,hashlib,json,types
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v4';pins={}
def raw(path,sha=None):
 path=str(path);b=Path(path).read_bytes();h=hashlib.sha256(b).hexdigest();assert sha is None or h==sha,path
 assert path not in pins or pins[path]==h,path
 pins[path]=h;return b
def doc(path,sha=None):return json.loads(raw(path,sha))
def byref(v):return doc(v['path'],v['sha256'])
def pinmap(v):
 for path,sha in v.items():raw(path,sha)
candidate=doc(C/'persistent-string-promotion-boundary-preparation-source-candidate-v4.json','ddb5c018fc6bb62ce366cf158007cce88df9e5aa637c04c8380a78c2e9b052d3')
correction=doc(C/'persistent-string-promotion-boundary-preparation-template-correction-v4.json','7e6b14fb9cb22836a6d931fb8f945091673e722a54bcedca0e970198f0513aa8')
for item in (candidate,correction):
 manifest=byref(item['manifest']);pinmap(manifest['checked_files']);byref(item['freeze'])
 assert item['execution_authorization']is item['proof_acceptance']is item['full_port_complete']is False
assert candidate['source']==correction['unchanged_source']
rejection=doc(C/'persistent-string-promotion-boundary-preparation-command-root-rejection-v4.json','8c9dccfac674e25e4e80a4092ea164f03de0a6697c7e6d561aecae1d88144cbc')
assert rejection['source_review_passed']is False and rejection['actual_capture_started']is False
assert correction['rejected_template']==candidate['command_template']
bad=byref(correction['rejected_template']);command=byref(correction['corrected_template'])
expected=json.loads(json.dumps(bad));expected['argv'][7]=candidate['source']['sha256'];assert expected==command
argv=command['argv'];assert len(argv)==9 and argv[6]==argv[7]==candidate['source']['sha256'] and argv[8]is None
source=raw(candidate['source']['path'],candidate['source']['sha256'])
oldpath=E/'persistent-string-promotion-boundary-preparation-source-v3/prepare.py';oldraw=raw(oldpath,'b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046')
changed=set('SELF ATTEMPT DEST REQUEST RUNNER_REVIEW BINDING BINDING_SHA MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA EXPECTED_FILES EXPECTED_BYTES'.split())
def split(rawvalue):
 tree=ast.parse(rawvalue);chosen={};other=[]
 for n in tree.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in changed:
   assert n.targets[0].id not in chosen;chosen[n.targets[0].id]=n.value
  else:other.append(ast.dump(n,include_attributes=False))
 assert set(chosen)==changed
 return chosen,other
oldnodes,oldrest=split(oldraw);newnodes,newrest=split(source);assert oldrest==newrest
assert ast.literal_eval(newnodes['EXPECTED_FILES'])==4282 and ast.literal_eval(newnodes['EXPECTED_BYTES'])==1432216344
# Execute only the two exact loader assignments and the exact main unpack.
# This does not run the loader, source main, file readers or any operational I/O.
def target_shape(statement):return ast.dump(ast.parse(statement).body[0].targets[0],include_attributes=False)
loader_tree=ast.parse(argv[4]);wanted={target_shape('p,h = value'),target_shape('sys.argv = value')}
assignments=[n for n in loader_tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and ast.dump(n.targets[0],include_attributes=False)in wanted]
assert len(assignments)==2
main=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main')
unpacks=[n for n in ast.walk(main)if isinstance(n,ast.Assign)and len(n.targets)==1 and ast.dump(n.targets[0],include_attributes=False)==target_shape('source_sha,request_sha = value')]
assert len(unpacks)==1
ns={'sys':types.SimpleNamespace(argv=['-c',*argv[5:8],'0'*64])}
exec(compile(ast.Module(body=assignments,type_ignores=[]),'<pure actual loader argument assignments>','exec'),ns)
assert len(ns['sys'].argv)==3
exec(compile(ast.Module(body=unpacks,type_ignores=[]),'<pure actual main argument unpack>','exec'),ns)
assert ns['source_sha']==argv[6] and ns['request_sha']=='0'*64
template=byref(candidate['root_request_template']);assert template['issued_utc']is None and len(template)==10
assert template['source']==candidate['source'] and template['binding']==candidate['binding']
assert command['root_request_path']==str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v5.json')
mat=byref(template['materializer_root_source_review']);assert mat['source_review_passed']is True and mat['blocking_findings']==[]
raw(template['materializer']['path'],template['materializer']['sha256'])
selection=doc(C/'persistent-string-promotion-boundary-selection-root-draft-review-v4.json','bdd168974b1d5d421361b13def4c1602d10d88bbf016a2b75c35e56075072559')
assert selection['binding']==candidate['binding'] and selection['input_count']==4282 and selection['total_input_bytes_stat_only']==1432216344
peer=doc(a.peer_path,a.peer_sha256);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['execution_authorization']is peer['proof_acceptance']is peer['full_port_complete']is False
pinmap(peer['checked_files'])
raw(__file__)
record=dict(schema='persistent_string_promotion_boundary_preparation_root_source_review_v4',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 source_review_passed=True,blocking_findings=[],source=candidate['source'],command_template=correction['corrected_template'],
 rejected_command_template=correction['rejected_template'],rejected_template_never_authorized_for_dispatch=True,
 independent_source_review={'path':a.peer_path,'sha256':a.peer_sha256},checked_files=dict(sorted(pins.items())),
 expected_input_count=4282,expected_input_bytes=1432216344,all_25_definitions_and_other_module_AST_unchanged=True,
 exact_loader_to_main_arguments_verified=True,actual_full_preparation_accepted=False,actual_capture_performed=False,
 compiler_launch_authorized=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-preparation-root-source-review-v4.json'
with out.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'checked_source_files':len(pins),'full_port_complete':False},sort_keys=True))
