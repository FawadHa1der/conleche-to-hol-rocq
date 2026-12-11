"""Root source-only capture and acceptance-helper review; no capture entrypoint."""
import ast, datetime, hashlib, json, stat, sys, types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'boundary-preparation-source-v7');OLD=E/(P+'boundary-preparation-source-v6');pins={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;pins[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def byref(v):return doc(v['path'],v['sha256'])
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
assert len(sys.argv)==2 and len(sys.argv[1])==64
candidate=doc(C/(P+'boundary-preparation-source-candidate-v7.json'),'b18036e5797f5864efcf2f0ceccbc4b355d51693362632bcf08c76b8cf0260de')
peerpath=C/(P+'boundary-preparation-independent-source-review-v7.json');peer=doc(peerpath,sys.argv[1])
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['source']==candidate['source']
for value in (candidate,peer):
 for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert value[k]is False
manifest=byref(candidate['manifest']);byref(candidate['freeze'])
for mapping in (manifest['checked_files'],peer['checked_files']):
 for p,h in mapping.items():raw(p,h)
oldraw=raw(OLD/'prepare.py','cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00').decode()
newraw=raw(candidate['source']['path'],'61d251bc8c7685ecfab5a0efe8c26fa43b6d9a83673106f14e798f3121b71ee0').decode()
expected={
 'SELF':"E/'persistent-string-promotion-boundary-preparation-source-v7/prepare.py'",
 'ATTEMPT':"E/'persistent-string-promotion-boundary-preparation-v8'",
 'REQUEST':"C/'persistent-string-promotion-boundary-preparation-root-disposition-v8.json'",
 'RUNNER_REVIEW':"C/'persistent-string-promotion-boundary-preparation-root-source-review-v7.json'",
 'BINDING':"E/'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'",
 'BINDING_SHA':repr('901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac'),
 'EXPECTED_FILES':'7719','EXPECTED_BYTES':'1666193488'}

def split(s):
 chosen={};rest=[]
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected:chosen[n.targets[0].id]=n.value
  else:rest.append(ast.dump(n))
 assert set(chosen)==set(expected);return chosen,rest
old,oldrest=split(oldraw);new,newrest=split(newraw);assert oldrest==newrest
for name,text in expected.items():assert ast.dump(new[name])==ast.dump(ast.parse(text,mode='eval').body)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(oldraw)==defs(newraw)and len(defs(newraw))==25
command=byref(candidate['command_template']);prior_command=doc(OLD/'command-template.json');argv=command['argv']
assert len(argv)==9 and argv[:5]==prior_command['argv'][:5] and argv[5]==candidate['source']['path'] and argv[6]==argv[7]==candidate['source']['sha256']and argv[-1]is None
assert command['root_request_path']==str(C/(P+'boundary-preparation-root-disposition-v8.json'))
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
template=byref(candidate['root_request_template']);assert len(template)==10 and template['issued_utc']is None and template['source']==candidate['source']and template['binding']==candidate['binding']
assert template['runner_root_source_review']=={'path':str(C/(P+'boundary-preparation-root-source-review-v7.json')),'sha256':None}
raw(template['materializer']['path'],template['materializer']['sha256']);mr=byref(template['materializer_root_source_review']);assert mr['source_review_passed']is True
terminal=byref(candidate['terminal_contract']);oldterminal=doc(OLD/'terminal-collection-contract.json')
assert {k for k in terminal if terminal[k]!=oldterminal[k]}=={'collection_path','outcome_path'}
assert terminal['collection_path']==str(E/(P+'boundary-preparation-root-launch-v8/tool-terminal-collection.json'))and terminal['outcome_path']==str(E/(P+'boundary-preparation-v8/outcome.json'))
selection=byref(candidate['selection_root_review']);assert selection['binding']==candidate['binding']and selection['input_count']==7719 and selection['total_input_bytes_stat_only']==1666193488
acceptance=raw(candidate['acceptance_helper']['path'],candidate['acceptance_helper']['sha256']).decode()
generator=raw(H/'acceptance/build-acceptance.py');ns={'__name__':'root_inert_acceptance_generator','__file__':str(H/'acceptance/build-acceptance.py')};exec(compile(generator,ns['__file__'],'exec'),ns)
parameters=doc(H/'acceptance/PARAMETERS.resolved.json');baseline=raw(ns['BASELINE'],ns['BASELINE_SHA']).decode()
generated,conserved=ns['generate_source'](baseline,parameters);assert generated==acceptance and conserved['literal_replacement_count']==21
assert defs(baseline)==defs(acceptance)and len(defs(acceptance))==4
byref(candidate['acceptance_contract'])
issuer=E/(P+'boundary-preparation-root-launch-v8/issue-request.py');raw(issuer,'3b7e7a7101de9b5345256bfba2bf6993de9f60c125002292e66f4a6d1ccad61b')
derivation=doc(H/'issuer-conservation.json');before=raw(derivation['baseline']['path'],derivation['baseline']['sha256']).decode();after=before
assert derivation['literal_count']==5
for a,b in derivation['changed_path_literals'].items():
 assert after.count(a)==1;after=after.replace(a,b)
assert after.encode()==raw(issuer)and defs(before)==defs(after)
raw(Path(__file__).resolve())
record=dict(schema='persistent_string_promotion_boundary_preparation_root_source_review_v7',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_review_passed=True,blocking_findings=[],source=candidate['source'],command_template=candidate['command_template'],independent_source_review=ref(peerpath),checked_files=dict(sorted(pins.items())),expected_input_count=7719,expected_input_bytes=1666193488,all_25_definitions_and_other_module_AST_unchanged=True,changed_assignments=sorted(expected),exact_loader_to_main_arguments_verified=True,acceptance_helper=candidate['acceptance_helper'],acceptance_helper_all4_definitions_unchanged=True,acceptance_helper_exact_literal_changes=21,root_request_issuer=ref(issuer),all_writers_must_be_quiescent_during_actual_reads=True,ancestor_identity_checks_unchanged=True,actual_full_preparation_accepted=False,actual_capture_performed=False,compiler_launch_authorized=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/(P+'boundary-preparation-root-source-review-v7.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_source_files':len(pins),'full_port_complete':False}))
