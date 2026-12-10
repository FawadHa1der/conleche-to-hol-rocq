"""Independent true-buffer fictional precommand controls, with fixture-only pin rebinding.

Only the candidate source bytes are read. The fixture rebinds its whitelist source
descriptor to fictional bytes so the production wrapper can be tested without
reading any actual retained failure evidence. No predicate is replaced.
"""
import builtins
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import subprocess

ROOT=Path('/workspace/conleche-to-hol-rocq')
SOURCE=ROOT/'verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()=='c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b'
B={'__name__':'_independent_v2_precommand'}
exec(compile(raw,str(SOURCE),'exec',dont_inherit=True,optimize=0),B)
ORIGINAL=B['SOURCES']['precommand_failure_controls']
CASES=[]
def sha(data):return hashlib.sha256(data).hexdigest()
def path(name):return B['E']+'/FICTIONAL_INDEPENDENT_V2/'+name
def checked(value):
 if not value:raise AssertionError('independent fictional assertion')
def fixture(change=None,missing=None,recorded='2035-01-01T00:00:02+00:00',jobs=None):
 buffers={path('control-%02d.bin'%i):('fictional control '+str(i)).encode()for i in range(11)}
 controls={p:sha(b)for p,b in buffers.items()}
 value={'schema':'hol_remaining100_success_portable_precommand_failure_root_disposition_v1','issuer':'root',
  'status':'collected_precommand_activation_refusal_preserved','actual_exit_code':1,'actual_tool_chunk':'804e7a','session_id':None,
  'recorded_utc':'2035-01-01T00:00:01+00:00','checked_files':copy.deepcopy(controls),
  'missing_required_pins':{},'observed_absent_destinations':[],'required_recovery':'fictional test',
  'root_cause':'fictional test','trace_source_line':320}
 for k in ('actual_archive_history_unchanged_since72360','actual_terminal_collected','failed_activation_and_request_will_not_be_reused',
  'fresh_serial_admission_still_required','source_v1_remains_clear','validation_precedes_output_mkdir_and_popen'):value[k]=True
 for k in ('archive_decoder_started','command_child_spawned','compiler_launch_authorized','process_or_resource_scan_performed',
  'receipt_created','proof_acceptance','full_port_complete'):value[k]=False
 whitelist={'schema':'persistent_string_promotion_boundary_precommand_control_whitelist_v1','checked_files':copy.deepcopy(controls),
  'root_disposition':None,'proof_acceptance':False,'full_port_complete':False}
 if change:change(value,whitelist,buffers)
 root_path=path('root-failure.json');root_raw=B['encode'](value);buffers[root_path]=root_raw
 whitelist['root_disposition']={'path':root_path,'sha256':sha(root_raw)}
 white_path=path('controls-source.json');white_raw=B['encode'](whitelist);buffers[white_path]=white_raw
 if missing is not None:buffers.pop(root_path if missing=='root' else path('control-%02d.bin'%missing))
 memory=B['Memory']({p:sha(b)for p,b in buffers.items()},buffers)
 B['SOURCES']['precommand_failure_controls']=(white_path,sha(white_raw))
 try:
  result=B['precommand_failure'](memory,[]if jobs is None else jobs,recorded)
  checked(result==value)
  checked(set(memory.files)==set(buffers))
 finally:B['SOURCES']['precommand_failure_controls']=ORIGINAL

def yes(name,fn):fn();CASES.append({'name':name,'kind':'positive','passed':True})
def no(name,fn):
 try:fn()
 except (ValueError,TypeError,KeyError):CASES.append({'name':name,'kind':'refusal','passed':True});return
 raise AssertionError('unexpected precommand buffer acceptance: '+name)
def main():
 yes('all eleven control leaves and root disposition authenticated',fixture)
 for i in range(11):no('each declared control is mandatory %02d'%i,lambda i=i:fixture(missing=i))
 no('root failure bytes mandatory',lambda:fixture(missing='root'))
 no('unknown whitelist field',lambda:fixture(lambda v,w,b:w.update(extra=True)))
 no('source whitelist proof authority',lambda:fixture(lambda v,w,b:w.update(proof_acceptance=True)))
 no('source whitelist full completion',lambda:fixture(lambda v,w,b:w.update(full_port_complete=True)))
 no('source whitelist unknown schema',lambda:fixture(lambda v,w,b:w.update(schema='other')))
 no('one actual map control changed only in root record',lambda:fixture(lambda v,w,b:v['checked_files'].update({next(iter(v['checked_files'])):'a'*64})))
 no('false controls cannot be accepted as history command',lambda:fixture(jobs=[{'collection':{'path':B['E']+'/hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json'}}]))
 no('root binding cannot predate failure',lambda:fixture(recorded='2035-01-01T00:00:00+00:00'))
 for k in ('actual_archive_history_unchanged_since72360','actual_terminal_collected','failed_activation_and_request_will_not_be_reused',
  'fresh_serial_admission_still_required','source_v1_remains_clear','validation_precedes_output_mkdir_and_popen'):
  no('truth integer alias rejected '+k,lambda k=k:fixture(lambda v,w,b:v.update({k:1})))
 for k in ('archive_decoder_started','command_child_spawned','compiler_launch_authorized','process_or_resource_scan_performed',
  'receipt_created','proof_acceptance','full_port_complete'):
  no('false integer alias rejected '+k,lambda k=k:fixture(lambda v,w,b:v.update({k:0})))
 no('failed exit bool alias',lambda:fixture(lambda v,w,b:v.update(actual_exit_code=True)))
 no('spurious failure session',lambda:fixture(lambda v,w,b:v.update(session_id=1)))
 no('failure result must be complete closed record',lambda:fixture(lambda v,w,b:v.pop('missing_required_pins')))
 no('different original terminal label',lambda:fixture(lambda v,w,b:v.update(actual_tool_chunk='other')))
 checked(B['SOURCES']['precommand_failure_controls']==ORIGINAL)

saved=[]
def denied(*args,**kwargs):raise AssertionError('independent fictional predicate attempted external I/O')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
 (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
 (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:main()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_v2_independent_precommand_buffer_checks_v1',
 'source_sha256':sha(raw),'check_count':len(CASES),'checks':CASES,'all_passed':True,'source_only':True,
 'fictional_whitelist_pin_rebinding_used':True,'production_predicate_spies_used':False,
 'actual_failure_controls_read':False,'actual_boundary_validated':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
