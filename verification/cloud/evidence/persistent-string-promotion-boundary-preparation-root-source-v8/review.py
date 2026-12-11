"""Root source-only review of concrete capture V8, templates and acceptance."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'boundary-preparation-source-v8');OLD=E/(P+'boundary-preparation-source-v7');pins={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_nlink','st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in pins or pins[str(p)]==d;pins[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def byref(r):return doc(r['path'],r['sha256'])
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert len(sys.argv)==3 and all(len(v)==64 for v in sys.argv[1:])
candidate=doc(C/(P+'boundary-preparation-source-candidate-v8.json'),sys.argv[1])
peerpath=C/(P+'boundary-preparation-independent-source-review-v8.json');peer=doc(peerpath,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['source']==candidate['source']and peer['reviewer']!='root'
for v in (candidate,peer):
 for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert v[k]is False
manifest=byref(candidate['manifest']);byref(candidate['freeze'])
for mapping in (manifest['files'],peer['checked_files']):
 for p,h in mapping.items():raw(p,h)
oldraw=raw(OLD/'prepare.py','61d251bc8c7685ecfab5a0efe8c26fa43b6d9a83673106f14e798f3121b71ee0').decode();newraw=raw(candidate['source']['path'],'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15').decode()
expected={
 'SELF':str(H/'prepare.py'),'ATTEMPT':str(E/(P+'boundary-preparation-v9')),'DEST':str(E/(P+'boundary-bindings-v7')),
 'REQUEST':str(C/(P+'boundary-preparation-root-disposition-v9.json')),'RUNNER_REVIEW':str(C/(P+'boundary-preparation-root-source-review-v8.json')),
 'BINDING':str(E/(P+'boundary-selection-v9-draft/boundary-bindings.draft.json')),'BINDING_SHA':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448',
 'MATERIALIZER':str(E/(P+'boundary-builder-source-v7/materialize_boundary.py')),'MATERIALIZER_SHA':'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d',
 'MATERIALIZER_REVIEW':str(C/(P+'boundary-builder-root-source-review-v7.json')),'MATERIALIZER_REVIEW_SHA':'054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0',
 'MAX_FILES':16384,'EXPECTED_FILES':13200,'EXPECTED_BYTES':1930776005}
def split(s):
 chosen={};rest=[]
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected:chosen[n.targets[0].id]=n.value
  else:rest.append(ast.dump(n))
 assert set(chosen)==set(expected);return chosen,rest
old,oldrest=split(oldraw);new,newrest=split(newraw);assert oldrest==newrest
for name,value in expected.items():
 node=new[name];actual=ast.literal_eval(node.args[0])if isinstance(node,ast.Call)else ast.literal_eval(node);assert actual==value
assert defs(oldraw)==defs(newraw)and len(defs(newraw))==25
command=byref(candidate['command_template']);prior_command=doc(OLD/'command-template.json');argv=command['argv']
expected_argv=list(prior_command['argv']);expected_argv[5:8]=[candidate['source']['path'],candidate['source']['sha256'],candidate['source']['sha256']]
assert argv==expected_argv and len(argv)==9 and argv[-1]is None
assert command==dict(prior_command,argv=expected_argv,root_request_path=expected['REQUEST'])
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
template=byref(candidate['root_request_template']);assert len(template)==10 and template['issued_utc']is None and template['source']==candidate['source']and template['binding']==candidate['binding']
assert template['runner_root_source_review']=={'path':expected['RUNNER_REVIEW'],'sha256':None}
assert template['materializer']=={'path':expected['MATERIALIZER'],'sha256':expected['MATERIALIZER_SHA']}
assert template['materializer_root_source_review']=={'path':expected['MATERIALIZER_REVIEW'],'sha256':expected['MATERIALIZER_REVIEW_SHA']}
raw(template['materializer']['path'],template['materializer']['sha256']);mr=byref(template['materializer_root_source_review'])
assert mr['source_review_passed']is True and mr['blocking_findings']==[]and mr['checked_files'][expected['MATERIALIZER']]==expected['MATERIALIZER_SHA']
terminal=byref(candidate['terminal_contract']);oldterminal=doc(OLD/'terminal-collection-contract.json')
assert {k for k in terminal if terminal[k]!=oldterminal[k]}=={'collection_path','outcome_path'}
assert terminal['collection_path']==str(E/(P+'boundary-preparation-root-launch-v9/tool-terminal-collection.json'))and terminal['outcome_path']==str(E/(P+'boundary-preparation-v9/outcome.json'))
selection=byref(candidate['selection_root_review']);assert candidate['selection_root_review']['sha256']=='060c5e0865d522329934f03c9ba3bb5b92b91ea2b47fe9082d02c6d6de614188'
assert selection['binding']==candidate['binding']and selection['input_count']==13200 and selection['total_input_bytes_stat_only']==1930776005
assert (selection['post_disposition_command_jobs'],selection['declared_worker_groups'],selection['declared_control_pids'])==(11,585,59)
acceptance=raw(candidate['acceptance_helper']['path'],'893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494').decode()
generator=raw(H/'acceptance/build-acceptance.py','8ed381df590bb48a89bb15c78cd444356d0f573c29a7f9e7a4016c85f510288a')
ns={'__name__':'root_inert_acceptance_generator','__file__':str(H/'acceptance/build-acceptance.py')};exec(compile(generator,ns['__file__'],'exec'),ns)
parameters=doc(H/'acceptance/PARAMETERS.resolved.json');baseline=raw(ns['BASELINE'],ns['BASELINE_SHA']).decode()
generated,conserved=ns['generate_source'](baseline,parameters);assert generated==acceptance and conserved['replacement_count']==27
assert defs(baseline)==defs(acceptance)and len(defs(acceptance))==4
contract=byref(candidate['acceptance_contract']);assert len(contract['exact_fields'])==24
issuer=E/(P+'boundary-preparation-root-launch-v9/issue-request.py');raw(issuer,'5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34')
assert candidate['request_issuer']==ref(issuer)
derivation=doc(issuer.parent/'issue-source-derivation.json');before=raw(derivation['baseline']['path'],derivation['baseline']['sha256']).decode();after=before
assert len(derivation['exact_path_replacements'])==6
for a,b in derivation['exact_path_replacements']:
 assert after.count(P+a)==1;after=after.replace(P+a,P+b)
assert after.encode()==raw(issuer)and defs(before)==defs(after)
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v8','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'source':candidate['source'],'command_template':candidate['command_template'],'independent_source_review':ref(peerpath),'checked_files':dict(sorted(pins.items())),'expected_input_count':13200,'expected_input_bytes':1930776005,'all_25_definitions_and_other_module_AST_unchanged':True,'changed_assignments':sorted(expected),'exact_loader_to_main_arguments_verified':True,'acceptance_helper':candidate['acceptance_helper'],'acceptance_helper_all4_definitions_unchanged':True,'acceptance_helper_exact_literal_changes':27,'root_request_issuer':ref(issuer),'all_writers_must_be_quiescent_during_actual_reads':True,'ancestor_identity_checks_unchanged':True,'count_cap':16384,'unchanged_leaf_byte_cap':256*2**20,'unchanged_total_byte_cap':2*2**30,'actual_full_preparation_accepted':False,'actual_capture_performed':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'boundary-preparation-root-source-review-v8.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_source_files':len(pins),'full_port_complete':False}))
