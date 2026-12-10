"""Pure decoder report relation tests, not actual decoding or complete admission."""
import ast
import base64
import builtins
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import subprocess

HERE=Path(__file__).resolve().parent
source=(HERE/'materialize_boundary.py').read_bytes()
B={'__name__':'_portable_report_tests'};exec(compile(source,str(HERE/'materialize_boundary.py'),'exec'),B)
sources={p:Path(p).read_bytes()for p,h in B['SOURCES'].values()}
for p,h in B['SOURCES'].values():assert hashlib.sha256(sources[p]).hexdigest()==h
template_path=B['E']+'/hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json'
sources[template_path]=Path(template_path).read_bytes()
pins={p:hashlib.sha256(raw).hexdigest()for p,raw in sources.items()}
memory=B['Memory'](pins,sources);factory,W,FIELDS=B['portable_pure'](memory)
assert pins[template_path]==W['SOURCE_PINS'][template_path]
cases=[]
def check(v):
 if not v:raise AssertionError('fixture assertion')
def yes(name,f):f();cases.append({'name':name,'expected':'pass','passed':True})
def no(name,f):
 try:f()
 except (ValueError,TypeError,KeyError):cases.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
def when(n):return '2035-01-01T00:00:%02d+00:00'%n
def fixture(change=None):
 m=B['Memory'](pins,sources)
 def put(path,value,raw=False):
  path=str(path);data=value if raw else B['encode'](value);h=hashlib.sha256(data).hexdigest()
  m.pins[path]=h;m.buffers[path]=data
  return {'path':path,'sha256':h}
 def extra(name,value):return put(B['OUTPUT']+'/FICTIONAL_ONLY/'+name,value)
 whole_raw=b'fictional whole bytes';whole={**put(W['ARCHIVE'],whole_raw,True),'bytes':len(whole_raw)}
 decoder={key:put(path,{'fictional_metadata_only':key})for key,path in W['FIXED_REFS'].items()}
 producer_manifest={'members':1645,'tar_end_zero_padding_bytes':9728}
 decoder['producer_manifest']=put(W['FIXED_REFS']['producer_manifest'],producer_manifest)
 decoder['producer_receipt']=put(W['JOBS']/('20350101T000000-'+'a'*32)/'receipt.json',{'fictional_receipt_only':True})
 decoder.update(schema='hol_remaining100_success_portable_root_bindings_v1',issuer='root',recorded_utc=when(5),
  archive=whole,compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False)
 template=json.loads(sources[template_path]);decoder['outer_argv']=list(template['argv']);decoder['outer_argv'][-1]=decoder['root_activation']['sha256']
 dr=put(W['BINDING'],decoder)
 observed=W['validate_binding'](decoder,template);observed[dr['path']]=dr['sha256']
 identity={'path':whole['path'],'kind':'file','sha256':whole['sha256'],'mode':0o100600,'uid':0,'gid':0,'dev':1,'ino':1,
  'nlink':1,'size':whole['bytes'],'mtime_ns':1,'ctime_ns':1}
 report={'schema':'hol_remaining100_success_portable_independent_archive_verification_v1','recorded_utc':when(15),
  'binding':dr,'archive_before':identity,'archive_after':copy.deepcopy(identity),'retained_metadata_and_source_pins':observed,
  'producer_receipt':decoder['producer_receipt'],'producer_tool_collection':decoder['tool_collection'],
  'tar':{'members':1645,'file_bytes':64,'last_payload_end':512},'gzip_inflated_bytes':10240,'terminal_zero_padding_bytes':9728,
  'single_gzip_crc_size_eof_and_no_trailing_member':True,'every_tar_member_kind_metadata_and_payload_verified':True,
  'original_archive_unchanged':True,'original_member_paths_opened':False,'archive_extracted':False,
  'original42729_terminal_still_lost':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
  'accepted_HOL_replay_units_unchanged':342,'external_legacy_payloads':copy.deepcopy(W['EXTERNAL']),
  'standalone_full_prior_evidence_closure':False,'kernel_executed':False,'compiler_launch_authorized':False,
  'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
 part={'index':0,'name':W['ARCHIVE'].name+'.part-000','bytes':len(whole_raw),'sha256':whole['sha256']}
 parts={'schema':'hol_remaining100_success_portable_parts_manifest_v1','archive_name':W['ARCHIVE'].name,
  'original_archive':whole,'binding':dr,'producer_manifest':decoder['producer_manifest'],'producer_receipt':decoder['producer_receipt'],
  'producer_tool_collection':decoder['tool_collection'],'parts':[part],
  'concatenation':{'bytes':whole['bytes'],'sha256':whole['sha256'],'materialized_combined_copy':False},
  'part_target_bytes':48*2**20,'part_ceiling_bytes':50*2**20,'verification':{'name':'independent-verification.json','sha256':None},
  'reconstruction':'Concatenate exactly the listed part names in index order; verify the full byte count and SHA256 before use.',
  'original_archive_unchanged':True,'external_legacy_payloads':copy.deepcopy(W['EXTERNAL']),
  'standalone_full_prior_evidence_closure':False,'original42729_terminal_still_lost':True,
  'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,'kernel_executed':False,
  'compiler_launch_authorized':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
 before_part=copy.deepcopy(part)
 representation={'mode':'parts','whole':whole,'parts':[{'path':str(W['OUT']/part['name']),'sha256':part['sha256'],'bytes':part['bytes']}]}
 if change:change(report,parts,representation)
 rr=put(W['OUT']/'independent-verification.json',report)
 if parts['verification']['sha256']is None:parts['verification']['sha256']=rr['sha256']
 pr=put(W['OUT']/'parts-manifest.json',parts)
 receipt={'outputs':{str(W['OUT']/before_part['name']):before_part['sha256'],rr['path']:rr['sha256'],pr['path']:pr['sha256']}}
 job={'receipt_refs':[extra('verification-receipt.json',receipt)],'outcome':extra('verification-outcome.json',{'started_utc':when(10),'finished_utc':when(20)})}
 binding={'preservation_manifest':decoder['producer_manifest'],'verification_result':rr,'parts_manifest':pr,'archive_representation':representation}
 return binding,m,{'verification_session':job},{},decoder,dr,W,FIELDS,64
def run(change=None):return B['portable_report_relation'](*fixture(change))

def tests():
 yes('closed source-produced report and ordered part relation',run)
 yes('selected source has strict V2 control parser',lambda:check(all(k in W for k in ('parse_fresh_proc_stat','validate_control_identity','leader'))))
 for label,change in [
  ('report extra field',lambda r,p,a:r.update(extra=True)),('parts extra field',lambda r,p,a:p.update(extra=True)),
  ('source input map incomplete',lambda r,p,a:r['retained_metadata_and_source_pins'].pop(next(iter(r['retained_metadata_and_source_pins'])))),
  ('archive identity bool alias',lambda r,p,a:r['archive_after'].update(uid=False)),
  ('archive changed inode',lambda r,p,a:r['archive_after'].update(ino=2)),
  ('archive wrong kind',lambda r,p,a:r['archive_before'].update(kind='directory')),
  ('archive hardlink',lambda r,p,a:(r['archive_before'].update(nlink=2),r['archive_after'].update(nlink=2))),
  ('raw byte count changed',lambda r,p,a:r['archive_before'].update(size=1)),
  ('tar count bool',lambda r,p,a:r['tar'].update(members=True)),('tar byte count changed',lambda r,p,a:r['tar'].update(file_bytes=65)),
  ('tar last end alignment',lambda r,p,a:r['tar'].update(last_payload_end=513)),
  ('padding disagrees with producer',lambda r,p,a:r.update(terminal_zero_padding_bytes=1024)),
  ('gzip size inconsistent',lambda r,p,a:r.update(gzip_inflated_bytes=20480)),
  ('gzip size bool',lambda r,p,a:r.update(gzip_inflated_bytes=True)),
  ('accepted count bool',lambda r,p,a:r.update(accepted_HOL_replay_units_unchanged=True)),
  ('report outside job interval',lambda r,p,a:r.update(recorded_utc=when(25))),
  ('missing gzip completion',lambda r,p,a:r.update(single_gzip_crc_size_eof_and_no_trailing_member=False)),
  ('member extraction forbidden',lambda r,p,a:r.update(archive_extracted=True)),
  ('original member paths not opened',lambda r,p,a:r.update(original_member_paths_opened=True)),
  ('parts digest mismatch actual output',lambda r,p,a:p['parts'][0].update(sha256='0'*64)),
  ('part index bool',lambda r,p,a:p['parts'][0].update(index=False)),
  ('part basename changed',lambda r,p,a:p['parts'][0].update(name='other')),
  ('part size mismatch',lambda r,p,a:p['parts'][0].update(bytes=1)),
  ('duplicate part row',lambda r,p,a:p['parts'].append(dict(p['parts'][0]))),
  ('concatenation copy flag bool alias',lambda r,p,a:p['concatenation'].update(materialized_combined_copy=0)),
  ('concatenation digest changed',lambda r,p,a:p['concatenation'].update(sha256='0'*64)),
  ('unknown concatenation field',lambda r,p,a:p['concatenation'].update(extra=True)),
  ('verification digest changed',lambda r,p,a:p['verification'].update(sha256='0'*64)),
  ('verification filename changed',lambda r,p,a:p['verification'].update(name='other.json')),
  ('part ceiling changed',lambda r,p,a:p.update(part_ceiling_bytes=51*2**20)),
  ('reconstruction text changed',lambda r,p,a:p.update(reconstruction='infer parts')),
  ('selected parts changed',lambda r,p,a:a['parts'][0].update(sha256='0'*64)),
  ('source external dependencies omitted',lambda r,p,a:p.update(external_legacy_payloads={})),
 ]:no(label,lambda change=change:run(change))
 for key in ('standalone_full_prior_evidence_closure','original_tool_terminal_collected','original_parent_exit_reobserved','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):
  no('report authority '+key,lambda key=key:run(lambda r,p,a:r.update({key:True})))
  no('parts authority '+key,lambda key=key:run(lambda r,p,a:p.update({key:True})))

saved=[]
def denied(*a,**k):raise AssertionError('forbidden I/O in pure report fixture')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
 (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
 (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:tests()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_builder_portable_report_checks_v1','source_only':True,
 'source_sha256':hashlib.sha256(source).hexdigest(),'input_source_pins':pins,'check_count':len(cases),'checks':cases,'all_passed':True,
 'scope':'Metadata relation component over fictional documents; not decoding, source clearance, full recipe/history or actual terminal validation.',
 'actual_input_or_archive_access':False,'actual_gate_or_job_created':False,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
