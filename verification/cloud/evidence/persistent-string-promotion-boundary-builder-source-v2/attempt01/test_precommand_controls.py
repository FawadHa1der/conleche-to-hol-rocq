"""Fictional value checks for precommand control binding; no actual controls read."""
import builtins,copy,hashlib,io,json,os,socket,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
raw=(HERE/'materialize_boundary.py').read_bytes()
B={'__name__':'_precommand_source_fixture'};exec(compile(raw,str(HERE/'materialize_boundary.py'),'exec'),B)
values={p:Path(p).read_bytes()for p,h in B['SOURCES'].values()}
for p,h in B['SOURCES'].values():assert hashlib.sha256(values[p]).hexdigest()==h
whitelist=json.loads(values[B['ref']('precommand_failure_controls')['path']])
cases=[]
def yes(name,fn):fn();cases.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
 try:fn()
 except (ValueError,TypeError,KeyError):cases.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
def fixture(change=None,jobs=None,recorded='2035-01-01T00:00:02+00:00'):
 v={'schema':'hol_remaining100_success_portable_precommand_failure_root_disposition_v1','issuer':'root',
 'status':'collected_precommand_activation_refusal_preserved','actual_exit_code':1,'actual_tool_chunk':'804e7a','session_id':None,
 'recorded_utc':'2035-01-01T00:00:01+00:00','checked_files':copy.deepcopy(whitelist['checked_files']),
 'missing_required_pins':{},'observed_absent_destinations':[],'required_recovery':'fictional source predicate fixture',
 'root_cause':'fictional source predicate fixture','trace_source_line':320}
 for k in ('actual_archive_history_unchanged_since72360','actual_terminal_collected','failed_activation_and_request_will_not_be_reused',
  'fresh_serial_admission_still_required','source_v1_remains_clear','validation_precedes_output_mkdir_and_popen'):v[k]=True
 for k in ('archive_decoder_started','command_child_spawned','compiler_launch_authorized','process_or_resource_scan_performed',
  'receipt_created','proof_acceptance','full_port_complete'):v[k]=False
 if change:change(v)
 return B['precommand_failure_contract'](v,whitelist,[]if jobs is None else jobs,recorded)
def tests():
 yes('fictional no-child disposition predicate accepts exact scope',fixture)
 yes('ordinary archive and future decoder collections remain distinct',lambda:fixture(jobs=[{'collection':{'path':B['E']+'/fictional-ordinary-collection.json'}}]))
 for k in ('actual_archive_history_unchanged_since72360','actual_terminal_collected','failed_activation_and_request_will_not_be_reused',
  'fresh_serial_admission_still_required','source_v1_remains_clear','validation_precedes_output_mkdir_and_popen'):
  no('missing literal prerequisite '+k,lambda k=k:fixture(lambda v:v.update({k:False})))
 for k in ('archive_decoder_started','command_child_spawned','compiler_launch_authorized','process_or_resource_scan_performed',
  'receipt_created','proof_acceptance','full_port_complete'):
  no('false no-child scope '+k,lambda k=k:fixture(lambda v:v.update({k:True})))
 for name,change in {
 'wrong schema':lambda v:v.update(schema='other'),
 'wrong issuer':lambda v:v.update(issuer='peer'),
 'wrong disposition status':lambda v:v.update(status='ordinary_job'),
 'successful exit':lambda v:v.update(actual_exit_code=0),
 'boolean failed exit':lambda v:v.update(actual_exit_code=True),
 'different direct terminal':lambda v:v.update(actual_tool_chunk='other'),
 'invented session':lambda v:v.update(session_id=1234),
 'incomplete11-entry whitelist':lambda v:v['checked_files'].pop(next(iter(v['checked_files']))),
 'substituted control digest':lambda v:v['checked_files'].update({next(iter(v['checked_files'])):'a'*64}),
 'extra disposition field':lambda v:v.update(extra=True),
 'missing disposition field':lambda v:v.pop('root_cause'),
 }.items():no(name,lambda change=change:fixture(change))
 no('precommand refusal must never become command history job',lambda:fixture(jobs=[{'collection':{'path':B['E']+'/hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json'}}]))
 no('boundary predates retained refusal',lambda:fixture(recorded='2035-01-01T00:00:00+00:00'))
 no('no source-control bypass for missing actual pinned root record',lambda:B['precommand_failure'](
  B['Memory']({p:hashlib.sha256(b).hexdigest()for p,b in values.items()},values),[],'2035-01-01T00:00:02+00:00'))
saved=[]
def denied(*a,**k):raise AssertionError('forbidden I/O/process/network in source fixture')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
 (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
 (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:tests()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_precommand_source_checks_v1','source_only':True,
 'source_sha256':hashlib.sha256(raw).hexdigest(),'check_count':len(cases),'all_passed':True,'checks':cases,
 'actual_precommand_records_read_or_validated':False,'actual_boundary_validated':False,'validator_spies_used':False,
 'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
