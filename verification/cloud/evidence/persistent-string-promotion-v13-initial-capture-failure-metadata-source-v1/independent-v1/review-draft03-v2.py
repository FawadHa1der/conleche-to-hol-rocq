"""Selected-draft review, extending independent fictional metadata fixture."""
import ast,copy,hashlib,json,shlex,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';A=C/'evidence/persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1';O=Path(__file__).parent
checks=[];checked={}
def need(v,label):
 assert v,label
 checks.append(label)
def raw(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();need(p.is_relative_to(C)and(h is None or h==d),'exact source metadata '+p.name);checked[str(p)]=d;return b
def load(b,p):
 n={'__name__':'_independent_fictional_failure_source','__file__':str(p)};exec(compile(b,str(p),'exec'),n);return n
need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free review')
base_report=json.loads(raw(O/'review.json','a8e6557e97337b281a0ad33e27ee7bb202f6122c1906c30878758f1e60f84b10'))
need(base_report['source_review_passed']is True and base_report['check_count']==67,'draft02 complete fictional/source review retained')
for p,h in base_report['checked_files'].items():raw(p,h)
raw(O/'review-draft02-tool-collection.json')
# Reuse only our own in-memory fixture construction, stopping before any tests
# or result writer. No author fixture or captured output metadata is loaded.
fixture_raw=raw(O/'review.py');marker=b'result=run();';need(fixture_raw.count(marker)==1,'exact fixture-only prefix')
fixture=load(fixture_raw.split(marker)[0],O/'review.py')
source_path=A/'validate_failure.draft03.py';source=raw(source_path,'4c449c03102a5d74ded4f2a7425dfe36f120fef8b5ada5e772b3acf1857eb0ac');old=raw(A/'validate_failure.draft02.py','e959ce45733ce892ce81054e9d91f4fcc00c7c0a49930c07a96da4a3efab5832')
tree=ast.parse(source);oldtree=ast.parse(old)
target=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_documents');oldtarget=next(n for n in oldtree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_documents')
need(len(target.body)==len(oldtarget.body)+8,'exact eight new issuer/quiet statements')
old_statements=[ast.dump(n,include_attributes=False)for n in oldtarget.body];new_statements=[ast.dump(n,include_attributes=False)for n in target.body]
cursor=0;extra=[]
for s in new_statements:
 if cursor<len(old_statements)and s==old_statements[cursor]:cursor+=1
 else:extra.append(s)
need(cursor==len(old_statements)and len(extra)==8,'every previous semantic statement preserved in order')
need(all(any(key in s for key in ['issuer_args','expected_issuer_argv','root_control_file_writes_only_during_capture','quiescence record no authority'])for s in extra),'all additions confined to issuer/quiet requirements')
left=[ast.dump(n,include_attributes=False)for n in tree.body if n is not target];right=[ast.dump(n,include_attributes=False)for n in oldtree.body if n is not oldtarget]
need(left==right,'all other module AST unchanged')
selected=load(source,source_path);baseline=fixture['ns'];docs=fixture['docs'];config=fixture['config'];journal=fixture['journal'];helper=fixture['helper'];refs=fixture['refs']
docs['issue_receipt']['arguments']={'cmd':shlex.join(['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['issuer']['path'],'--root-source-review-sha256',refs['capture_root']['sha256']]),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
docs['quiescence'].update(root_control_file_writes_only_during_capture=True,gate_issued=False,compiler_launch_authorized=False)
def run(ds=docs,cfg=config,mod=selected):return mod['validate_documents'](cfg,ds,journal,helper)
need(run()==run(mod=baseline),'selected full wholly fictional failed-capture fixture unchanged')
def refuse(fn,label):
 try:fn()
 except (ValueError,KeyError,TypeError,AssertionError):need(True,label);return
 raise AssertionError('accepted '+label)
for kind in ['wrong_cmd','missing_args','extra_arg','boolean_wait','missing_quiet','false_quiet','gate_true','compiler_true']:
 ds=dict(docs)
 if kind in ['wrong_cmd','missing_args','extra_arg','boolean_wait']:
  ds['issue_receipt']=copy.deepcopy(docs['issue_receipt'])
  if kind=='wrong_cmd':ds['issue_receipt']['arguments']['cmd']+=' wrong'
  elif kind=='missing_args':del ds['issue_receipt']['arguments']
  elif kind=='extra_arg':ds['issue_receipt']['arguments']['tty']=False
  else:ds['issue_receipt']['arguments']['yield_time_ms']=True
 else:
  ds['quiescence']=dict(docs['quiescence'])
  if kind=='missing_quiet':del ds['quiescence']['root_control_file_writes_only_during_capture']
  elif kind=='false_quiet':ds['quiescence']['root_control_file_writes_only_during_capture']=False
  elif kind=='gate_true':ds['quiescence']['gate_issued']=True
  else:ds['quiescence']['compiler_launch_authorized']=True
 need(run(ds=ds,mod=baseline)['first_pass_metadata_verified']is True,'draft02 accepted missing guard '+kind)
 refuse(lambda ds=ds:run(ds=ds),'draft03 rejects '+kind)
cfg=dict(config);cfg['expected_exit_code']=True;refuse(lambda:run(cfg=cfg),'boolean expected exit remains rejected')
ds=dict(docs);ds['issue_receipt']=copy.deepcopy(docs['issue_receipt']);ds['issue_receipt']['result']['exit_code']=False;refuse(lambda:run(ds=ds),'boolean issuer exit remains rejected')
raw(Path(__file__))
review={'schema':'promotion_v13_initial_capture_failure_validator_independent_source_review_v2','reviewer':'/root/capture_phase_recovery/phase_peer','source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'selected_source':{'path':str(source_path),'sha256':hashlib.sha256(source).hexdigest()},'prior_fictional_source_review':{'path':str(O/'review.json'),'sha256':checked[str(O/'review.json')]},'check_count':len(checks),'prior_check_count':67,'checks':checks,'wholly_fictional_fixture_rows':15714,'independent_fixture_reused_not_author_fixture':True,'eight_issuer_quiet_guard_counterexamples_old_accept_new_reject':True,'both_typed_exit_counterexamples_still_reject':True,'all_other_source_AST_preserved':True,'actual_output_metadata_opened':False,'actual_validator_invoked':False,'root_disposition_issued':False,'payload_or_provider_or_consumer_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'final-review.json'
with p.open('x')as f:json.dump(review,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'check_count':len(checks),'prior_checks':67,'full_port_complete':False},sort_keys=True))
