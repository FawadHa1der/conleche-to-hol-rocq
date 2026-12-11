"""Root source-only capture and acceptance-helper review; no capture entrypoint."""
import ast, datetime, hashlib, json, stat, sys, types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'boundary-preparation-source-v6');OLD=E/(P+'boundary-preparation-source-v5');pins={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;pins[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def byref(v):return doc(v['path'],v['sha256'])
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
assert len(sys.argv)==2 and len(sys.argv[1])==64
candidate=doc(C/(P+'boundary-preparation-source-candidate-v6.json'),'2af4c009e921e9eed4626aa986c2f1e28f085c3926617d572fe22c73732cc820')
peerpath=C/(P+'boundary-preparation-independent-source-review-v6.json');peer=doc(peerpath,sys.argv[1])
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['source']==candidate['source']
for value in (candidate,peer):
 for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert value[k]is False
manifest=byref(candidate['manifest']);byref(candidate['freeze'])
for mapping in (manifest['checked_files'],peer['checked_files']):
 for p,h in mapping.items():raw(p,h)
oldraw=raw(OLD/'prepare.py','17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e').decode()
newraw=raw(candidate['source']['path'],'cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00').decode()
expected={
 'SELF':"E/'persistent-string-promotion-boundary-preparation-source-v6/prepare.py'",
 'ATTEMPT':"E/'persistent-string-promotion-boundary-preparation-v7'",
 'DEST':"E/'persistent-string-promotion-boundary-bindings-v6'",
 'REQUEST':"C/'persistent-string-promotion-boundary-preparation-root-disposition-v7.json'",
 'RUNNER_REVIEW':"C/'persistent-string-promotion-boundary-preparation-root-source-review-v6.json'",
 'BINDING':"E/'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json'",
 'BINDING_SHA':repr('e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'),
 'MATERIALIZER':"E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py'",
 'MATERIALIZER_SHA':repr('ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd'),
 'MATERIALIZER_REVIEW':"C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json'",
 'MATERIALIZER_REVIEW_SHA':repr('e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280'),
 'EXPECTED_FILES':'7570','EXPECTED_BYTES':'1638318523'}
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
assert command['root_request_path']==str(C/(P+'boundary-preparation-root-disposition-v7.json'))
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
template=byref(candidate['root_request_template']);assert len(template)==10 and template['issued_utc']is None and template['source']==candidate['source']and template['binding']==candidate['binding']
assert template['runner_root_source_review']=={'path':str(C/(P+'boundary-preparation-root-source-review-v6.json')),'sha256':None}
raw(template['materializer']['path'],template['materializer']['sha256']);mr=byref(template['materializer_root_source_review']);assert mr['source_review_passed']is True
terminal=byref(candidate['terminal_contract']);oldterminal=doc(OLD/'terminal-collection-contract.json')
assert {k for k in terminal if terminal[k]!=oldterminal[k]}=={'collection_path','outcome_path'}
assert terminal['collection_path']==str(E/(P+'boundary-preparation-root-launch-v7/tool-terminal-collection.json'))and terminal['outcome_path']==str(E/(P+'boundary-preparation-v7/outcome.json'))
selection=byref(candidate['selection_root_review']);assert selection['binding']==candidate['binding']and selection['input_count']==7570 and selection['total_input_bytes_stat_only']==1638318523
acceptance=raw(candidate['acceptance_helper']['path'],candidate['acceptance_helper']['sha256']).decode()
generator=raw(H/'acceptance/build-acceptance.py');ns={'__name__':'root_inert_acceptance_generator','__file__':str(H/'acceptance/build-acceptance.py')};exec(compile(generator,ns['__file__'],'exec'),ns)
parameters=doc(H/'acceptance/PARAMETERS.resolved.json');baseline=raw(ns['BASELINE'],ns['BASELINE_SHA']).decode()
generated,conserved=ns['generate_source'](baseline,parameters);assert generated==acceptance and conserved['literal_replacement_count']==27
assert defs(baseline)==defs(acceptance)and len(defs(acceptance))==4
byref(candidate['acceptance_contract'])
issuer=E/(P+'boundary-preparation-root-launch-v7/issue-request.py');raw(issuer,'a332501ea9ea64e1dd33d7c39cc4da104438b991e005bb07f74ef586b3e09954')
derivation=doc(issuer.parent/'issue-source-derivation.json');before=raw(derivation['baseline']['path'],derivation['baseline']['sha256']).decode();after=before
for a,b in derivation['exact_path_replacements']:
 assert after.count(P+a)==1;after=after.replace(P+a,P+b)
assert after.encode()==raw(issuer)and defs(before)==defs(after)
raw(Path(__file__).resolve())
record=dict(schema='persistent_string_promotion_boundary_preparation_root_source_review_v6',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_review_passed=True,blocking_findings=[],source=candidate['source'],command_template=candidate['command_template'],independent_source_review=ref(peerpath),checked_files=dict(sorted(pins.items())),expected_input_count=7570,expected_input_bytes=1638318523,all_25_definitions_and_other_module_AST_unchanged=True,changed_assignments=sorted(expected),exact_loader_to_main_arguments_verified=True,acceptance_helper=candidate['acceptance_helper'],acceptance_helper_all4_definitions_unchanged=True,acceptance_helper_exact_literal_changes=27,root_request_issuer=ref(issuer),all_writers_must_be_quiescent_during_actual_reads=True,ancestor_identity_checks_unchanged=True,actual_full_preparation_accepted=False,actual_capture_performed=False,compiler_launch_authorized=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/(P+'boundary-preparation-root-source-review-v6.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_source_files':len(pins),'full_port_complete':False}))
