"""Root finite source review of the independent boundary driver; no runtime calls."""
import argparse, ast, datetime, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);args=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v4';checked={}
def read(p,d=None):
 p=Path(p);assert p.stat().st_size<=16*2**20,('metadata cap',str(p));raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),s,d);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def desc(v):return doc(v['path'],v['sha256'])
manifest=doc(H/'manifest.json','b2b9e5a860d5559d84cd6c06f717fbfd15165d3e4e0940fffc92574a284d0375')
assert len(manifest['checked_files'])==manifest['file_count']==80
for path,digest in manifest['checked_files'].items():assert len(read(path,digest))==manifest['file_sizes'][path]
assert sum(manifest['file_sizes'].values())==manifest['total_bytes']==2619741
freeze=doc(H/'freeze.json','2619bd5885732e460701560f695ea9ca7ac2cee5136315b0daec6ca0b418a349')
assert freeze['manifest']==ref(H/'manifest.json') and freeze['source']==ref(H/'review.py')
assert [freeze[k]for k in ('candidate_source_checks','generator_fixture_checks','main_parameter_handoff_checks')]==[124,104,31]
peer=doc(args.peer_path,args.peer_sha256)
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['proof_acceptance']is peer['full_port_complete']is False
for path,digest in peer['checked_files'].items():read(path,digest)
oldp=E/'persistent-string-promotion-final-boundary-review-source-v3/review.py'
oldraw=read(oldp,'119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177').decode();newraw=read(H/'review.py','60f531b28c5cc289828336c6e6ddda33f8d013b20803733918b4468a17779209').decode();old=ast.parse(oldraw);new=ast.parse(newraw)
allowed={'CAPSULE','GATE','HERE','OUT','REQUIRED_CONTROL_PINS','ROOT_PREPARATION_ACCEPTANCE','ROOT_REVIEW','SOURCES'}
def defs(tree):return {n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
assert defs(old)==defs(new) and len(defs(new))==22
def segments(tree,raw):return {n.name:ast.get_source_segment(raw,n)for n in tree.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
assert segments(old,oldraw)==segments(new,newraw)
def fixed(tree):return [ast.dump(n,include_attributes=False)for n in tree.body if not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in allowed for t in n.targets))]
assert fixed(old)==fixed(new)
def assignments(tree):return {t.id:ast.dump(n.value,include_attributes=False)for n in tree.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
oa,na=assignments(old),assignments(new);assert set(oa)==set(na)and {k for k in oa if oa[k]!=na[k]}==allowed
ns={'__name__':'_root_source_metadata','__file__':str(H/'review.py')};exec(compile(new,str(H/'review.py'),'exec'),ns)
contract=doc(H/'CONTRACT.json','45a4cd3bad123cf91dffc2daaa9792b768ceca0094bc201e38a79322cec31f4c')
assert contract['schema']=='persistent_string_promotion_final_boundary_review_source_contract_v4'
assert contract['source']==ref(H/'review.py')
assert contract['fixed_source_dependencies']=={str(p):d for p,d in ns['SOURCES'].values()}
assert [contract[k]for k in ('support_history_job_count','support_history_leader_count','support_history_control_count')]==[7,467,42]
assert all(contract[k]is None for k in ('actual_capsule_hash','actual_capture_acceptance_hash','actual_prepared_history_hash'))
assert all(contract[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
assert ns['MIN_HEADROOM']==11*2**30
assert ns['CAPSULE']==C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json' and ns['OUT']==E/'persistent-string-promotion-final-boundary-review-v6'
assert ns['ROOT_PREPARATION_ACCEPTANCE']==C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json' and ns['GATE']==E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json'
assert ns['ROOT_REVIEW']==C/'persistent-string-promotion-final-boundary-review-root-source-review-v4.json'
for p,d in ns['SOURCES'].values():read(p,d)
for p,d in {**ns['BOOTSTRAP_SOURCES'],**ns['REQUIRED_CONTROL_PINS']}.items():read(p,d)
for key,v in contract['source_clearances'].items():
 review=desc(v)
 if key=='selection_root':assert review['status']=='corrected_additive_metadata_selection_reviewed_pending_quiescent_physical_capture' and review['all_7570_prior_physical_pins_unchanged']is True
 else:assert review['source_review_passed']is True and review['blocking_findings']==[]
 assert review['proof_acceptance']is review['full_port_complete']is False
binding=desc(contract['original_binding']);assert len(binding['input_refs'])==7719 and len(binding['post_disposition_jobs'])==7 and len(binding['all_known_control_pids'])==42
assert str(Path(__file__).resolve())not in binding['input_refs'] and str(ns['ROOT_REVIEW'])not in binding['input_refs']
writerp=C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json';writer=doc(writerp,'8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157')
assert writer['source_review_passed']is True and writer['blocking_findings']==[]
wc=doc(H/'writer-closure-requirements.json','2e4b13a05cc94f0866c9d3ae9c23219ee0e2735002d9f0ed0985e0523088152b');assert wc['required_writer_root_source_review']==ref(writerp)
assert wc['required_writer_root_checked_files']==manifest['required_writer_root_context_bound_without_dereference']==writer['checked_files'] and len(writer['checked_files'])==46
for p,d in {**wc['fixed_source_control_pins'],**writer['checked_files']}.items():read(p,d)
app=doc(H/'retry-v2/selected-source-applicability.json','9110a2355750f605be8e92fd512daf6d0c0b095d0577d25e351f473d7cc8b2db')
assert app==manifest['selected_acceptance_source_applicability']
author=desc(app['author_record']);independent=desc(app['independent_review']);root=desc(app['root_review'])
assert independent['source_applicability_review_passed']is root['source_applicability_review_passed']is True
assert root['author_record']==app['author_record'] and root['independent_review']==app['independent_review']
assert len(root['checked_files'])==22
for p,d in root['checked_files'].items():read(p,d)
historical=desc(app['historical_acceptance_contract']);selected=desc(app['selected_acceptance_contract'])
assert {k for k in historical if historical[k]!=selected[k]}=={'tool_terminal_collection_path'} and set(historical)==set(selected)
assert selected['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json')
assert ns['SOURCES']['preparation_acceptance_contract']==(Path(app['selected_acceptance_contract']['path']),app['selected_acceptance_contract']['sha256'])
for review in (author,independent,root):assert review['proof_acceptance']is review['full_port_complete']is False
command=doc(H/'command-template.json','3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589');argv=command['argv']
loader=read(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
assert len(argv)==9 and argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c'] and argv[4]==loader.decode() and argv[5]==str(H/'review.py') and argv[6]==argv[7]==checked[str(H/'review.py')] and argv[8]is None
assert command['capsule_path']==str(ns['CAPSULE'])
cap=doc(H/'capsule-template.json','d66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073');assert len(cap)==20 and set(cap)==set(ns['CAPSULE_FIELDS'].split()) and cap['source']==ref(H/'review.py') and cap['root_source_review']=={'path':str(ns['ROOT_REVIEW']),'sha256':None}
assert cap['original_binding']==contract['original_binding'] and cap['input_refs']=={} and cap['recorded_utc']is None
assert all(cap[k]is False for k in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete'))
terminal=doc(H/'terminal-collection-contract.json','89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c')
assert len(terminal['collection_fields'])==11 and terminal['all_start_poll_terminal_returns_required']is True and terminal['root_must_accept_actual_terminal_before_writer_request']is True
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_root_source_review_v4','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'review.py'),'checked_files':dict(sorted(checked.items())),'independent_source_review':ref(args.peer_path),'writer_root_source_clearance':ref(writerp),'selected_source_applicability':app,'all_22_definitions_byte_and_ast_conserved':True,'exact_changed_assignments':sorted(allowed),'complete_writer_source_context_rehashed':46,'complete_applicability_root_context_rehashed':22,'exact_loader_source_argument_handoff_verified':True,'source_protocol_author_checks':124,'source_review_passed':True,'blocking_findings':[],'actual_boundary_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();ns['ROOT_REVIEW'].open('xb').write(raw)
print(json.dumps({'root_review':{'path':str(ns['ROOT_REVIEW']),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'execution_authorization':False,'full_port_complete':False}))
