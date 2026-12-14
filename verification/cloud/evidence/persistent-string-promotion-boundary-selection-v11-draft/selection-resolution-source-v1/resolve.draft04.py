"""Bounded source-only resolution and advisory lstat census; no runtime binding.

The root caller authenticates this exact script before launching and supplies its
SHA256 plus an independently selected static-role-contract descriptor. Only fixed
source metadata is opened and hashed. Selected payload leaves are lstat'ed only.
"""
import copy
import datetime
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'
TEMPLATE={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/configuration.pending.json', 'sha256': 'de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'}
FIXED={'downstream_component_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-independent-v1/review.json', 'sha256': '2ac3227ea320880fffe5f01fc7d7eef62bd3606f3fccb9f5bfcc8db2bb53897e'}, 'downstream_component_root': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-v13-downstream-summary-root-source-review-v1.json', 'sha256': 'dd69f95b56be15e392b32f1a22ffb97e26a3a5ffb9b7b7479ae94e1aacd18676'}, 'selection_assembler_source': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/assembler-source-v1/planner.draft04.py', 'sha256': '0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'}, 'selection_assembler_source_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/assembler-independent-v1/review.json', 'sha256': '29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699'}, 'selection_assembler_source_root': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-v13-selection-planner-root-source-review-v2.json', 'sha256': 'bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445'}}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False}
TRUE_ROLE_FIELDS={'source_only','initial_selection_requires_only_fixed_planner_closure','contract_nested_descriptors_do_not_expand_initial_selection','concrete_capture_embeds_final_binding_and_is_later_control','later_control_closure_must_be_explicit_and_reviewed'}
ROLE_FIELDS=TRUE_ROLE_FIELDS|set(FALSE)|{'schema','issuer','physical_identity_or_current_absence_observed','paths','phase_equations','limits','initial_selection_scope','excluded_until_later','later_required_controls','allocation_obligations','source_references','recorded_utc','root_planner_authorship_clarification'}
MAX_LEAF=32*2**20
MAX_METADATA=128*2**20

def need(value,message):
 if not value:raise ValueError(message)

def digest(raw):return hashlib.sha256(raw).hexdigest()

def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b

def descriptor(value,*,metadata=False):
 need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor')
 p,h=value['path'],value['sha256']
 need(type(p)is str and 1<len(p)<=4096 and p.startswith('/')and chr(0)not in p and chr(92)not in p and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical absolute descriptor path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete SHA256')
 if metadata:need(Path(p).is_relative_to(C),'bounded cloud source-metadata path')
 return p,h

def pairs(items):
 result={}
 for k,v in items:
  need(type(k)is str and k not in result,'unique JSON keys');result[k]=v
 return result

def finite_float(text):
 value=float(text);need(math.isfinite(value),'finite JSON number');return value

def strict(raw):
 return json.loads(raw,object_pairs_hook=pairs,parse_float=finite_float,parse_constant=lambda value:(_ for _ in ()).throw(ValueError('finite JSON number')))

def encode(value):return (json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()

def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()

def identity(s):
 return {'device':s.st_dev,'inode':s.st_ino,'mode':s.st_mode,'size':s.st_size,'mtime_ns':s.st_mtime_ns,'ctime_ns':s.st_ctime_ns}

def parents(path):
 # These snapshots reject observed symlinks; they are not a race-free identity
 # protocol. Exact source digests supply metadata authority.
 for parent in reversed(Path(path).parents):
  s=parent.lstat();need(stat.S_ISDIR(s.st_mode),'observed real directory parent: '+str(parent))

class Metadata:
 def __init__(self):
  self.buffers={};self.pins={};self.total=0
 def raw(self,ref):
  p,h=descriptor(ref,metadata=True)
  if p in self.buffers:
   need(self.pins[p]==h,'conflicting cached source descriptor')
   return self.buffers[p]
  path=Path(p);parents(path);before=path.lstat()
  need(stat.S_ISREG(before.st_mode)and 0<=before.st_size<=MAX_LEAF,'bounded regular source metadata')
  need(self.total+before.st_size<=MAX_METADATA,'bounded retained source metadata total')
  fd=os.open(p,os.O_RDONLY|os.O_CLOEXEC|os.O_NOFOLLOW)
  try:
   opened=os.fstat(fd);need(identity(before)==identity(opened),'same opened source metadata')
   with os.fdopen(fd,'rb',closefd=False)as f:raw=f.read(before.st_size+1)
   after=os.fstat(fd)
  finally:os.close(fd)
  need(identity(before)==identity(after)==identity(path.lstat())and len(raw)==before.st_size,'stable bounded source metadata read')
  need(digest(raw)==h,'exact source metadata SHA256')
  self.buffers[p]=raw;self.pins[p]=h;self.total+=len(raw)
  return raw
 def doc(self,ref):return strict(self.raw(ref))

def validate_role(contract,template,proposal):
 need(type(contract)is dict and set(contract)==ROLE_FIELDS,'closed root role contract')
 need(contract['schema']=='promotion_v13_role_pre_selection_static_contract_v1'and contract['issuer']=='root','root static role contract')
 need(all(contract[k]is True for k in TRUE_ROLE_FIELDS),'exact static-stage commitments')
 need(all(contract[k]is False for k in FALSE)and contract['physical_identity_or_current_absence_observed']is False,'no operational authority or observation')
 for key,expected in [('paths',proposal['paths']),('phase_equations',template['phase_equations']),('limits',template['limits'])]:
  need(same(contract[key],expected),'type-exact static '+key)
 for key in ('initial_selection_scope','excluded_until_later','allocation_obligations'):
  need(type(contract[key])is list and len(contract[key])>0 and all(type(s)is str and bool(s.strip())for s in contract[key]),'explicit '+key)
 roles={'boundary','capsule_U','capture_acceptance','capture_source','fresh_scan','post_and_guard','writer'}
 need(type(contract['later_required_controls'])is dict and set(contract['later_required_controls'])==roles and all(type(s)is str and bool(s.strip())for s in contract['later_required_controls'].values()),'closed later role obligations')
 refs=contract['source_references']
 need(type(refs)is dict and set(refs)=={'core_metadata_transformer_root_for_later_stage','downstream_transformer_root','path_proposal','pending_selection_contract','phase_ledger_clarification'},'closed non-expanding narrative references')
 for ref in refs.values():descriptor(ref,metadata=True)
 need(same(refs['downstream_transformer_root'],FIXED['downstream_component_root'])and same(refs['path_proposal'],template['known_source_anchors']['root_paths_proposal'])and same(refs['pending_selection_contract'],TEMPLATE),'exact known source references')
 need(type(contract['root_planner_authorship_clarification'])is str and bool(contract['root_planner_authorship_clarification'].strip()),'explicit authorship clarification')
 stamp=contract['recorded_utc'];need(type(stamp)is str,'recorded UTC text')
 parsed=datetime.datetime.fromisoformat(stamp);need(parsed.tzinfo is not None and parsed.utcoffset()==datetime.timedelta(0),'recorded UTC timezone')

def resolve(reader,role_ref):
 descriptor(role_ref,metadata=True)
 template=reader.doc(TEMPLATE)
 need(set(template['pending_pre_selection_descriptors'])==set(FIXED)|{'role_specific_pre_selection_static_contract'},'exact six static slots')
 need(all(value is None for value in template['pending_pre_selection_descriptors'].values()),'fixed template remains pending')
 config=copy.deepcopy(template)
 config['pending_pre_selection_descriptors']={**copy.deepcopy(FIXED),'role_specific_pre_selection_static_contract':copy.deepcopy(role_ref)}
 for ref in template['known_source_anchors'].values():reader.raw(ref)
 for ref in config['pending_pre_selection_descriptors'].values():reader.raw(ref)
 contract=reader.doc(role_ref);proposal=reader.doc(template['known_source_anchors']['root_paths_proposal'])
 validate_role(contract,template,proposal)
 # Freeze the constructed configuration bytes before invoking the exact planner.
 # No timestamp, generated history, runtime binding or admission is created.
 config_raw=encode(config);config_from_bytes=strict(config_raw)
 need(same(config_from_bytes,config),'exact resolved configuration round trip')
 source=FIXED['selection_assembler_source'];raw=reader.raw(source)
 namespace={'__name__':'_reviewed_selection_planner','__file__':source['path']}
 exec(compile(raw,source['path'],'exec',dont_inherit=True,optimize=0),namespace)
 wanted={TEMPLATE['path']}|{v['path']for v in template['known_source_anchors'].values()}|{v['path']for v in config['pending_pre_selection_descriptors'].values()}
 supplied={p:reader.buffers[p]for p in wanted}
 declaration=namespace['derive_declared_selection'](config_from_bytes,supplied)
 need(declaration['concrete_runtime_binding_emitted']is False and declaration['complete_phase_budget_admitted']is False,'planner grants no runtime authority')
 need(all(declaration[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')),'planner grants no proof authority')
 return config_raw,declaration

def output_path(value,pins):
 ref={'path':value,'sha256':'0'*64};p,_=descriptor(ref,metadata=True);path=Path(p)
 need(path.parent==D and re.fullmatch('source-resolution-observation-[a-z0-9][a-z0-9-]*',path.name)is not None,'dedicated direct-child source observation directory')
 need(not any(q==p or q.startswith(p+'/')for q in pins),'output does not overlap selected leaves')
 parents(path)
 try:path.lstat()
 except FileNotFoundError:return path
 raise ValueError('exclusive fresh output directory required')

def census(pins,limits):
 need(type(pins)is dict and bool(pins),'explicit declared pin map')
 rows={};total=0;largest=0;peak=0;started=now()
 for p,h in sorted(pins.items()):
  descriptor({'path':p,'sha256':h});path=Path(p);parents(path);s=path.lstat()
  need(stat.S_ISREG(s.st_mode)and type(s.st_size)is int and s.st_size>=0,'observed regular physical leaf: '+p)
  rows[p]={'declared_sha256':h,'size':s.st_size,'lstat_snapshot':identity(s)}
  peak=max(peak,total+2*s.st_size);total+=s.st_size;largest=max(largest,s.st_size)
 return {'schema':'promotion_v13_source_resolution_advisory_stat_census_v1','started_utc':started,'finished_utc':now(),'rows':rows,'file_count':len(rows),'physical_bytes':total,'largest_leaf_bytes':largest,'sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes':peak,'raw_upper_envelope_scope':'Exact arithmetic from advisory sorted leaf sizes for retained prefix plus simultaneous chunks and joined leaf. It is an upper envelope, not an observed allocation or RSS peak; join may alias a single chunk, and Python object overhead is excluded.','count_with_generated_history_reservation_within_limit':len(rows)+limits['capture_history_reserved_slots']<=limits['files'],'observed_leaves_within_limit':largest<=limits['leaf_bytes'],'observed_aggregate_within_limit':total<=limits['aggregate_bytes'],'necessary_provider_physical_margin_before_history_and_later_controls':limits['necessary_provider_physical_max_bytes']-total,'necessary_provider_bound_before_history_and_later_controls':total<=limits['necessary_provider_physical_max_bytes'],'limits':copy.deepcopy(limits),'exact_selected_payload_hashes_verified':False,'selected_nonmetadata_payload_contents_read':False,'whole_map_identity_or_current_absence_accepted':False,'generated_history_and_later_controls_counted':False,'final_phase_budget_admitted':False,'python_heap_or_rss_bound_proved':False,**FALSE}

def write_new(path,raw):
 fd=os.open(str(path),os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_CLOEXEC|os.O_NOFOLLOW,0o644)
 try:
  with os.fdopen(fd,'wb',closefd=False)as f:f.write(raw);f.flush();os.fsync(fd)
 finally:os.close(fd)

def main():
 need(sys.flags.isolated and sys.dont_write_bytecode,'isolated no-bytecode execution')
 need(len(sys.argv)==5,'usage: resolve.py EXPECTED_DRIVER_SHA ROLE_CONTRACT_PATH ROLE_CONTRACT_SHA OUTPUT_DIRECTORY')
 reader=Metadata();self_ref={'path':str(Path(__file__).absolute()),'sha256':sys.argv[1]};reader.raw(self_ref)
 role_ref={'path':sys.argv[2],'sha256':sys.argv[3]};config_raw,declaration=resolve(reader,role_ref)
 pins=declaration['input_refs'];out=output_path(sys.argv[4],pins)
 config=strict(config_raw);observed=census(pins,config['limits'])
 # No further reads of selected payload contents occur in publication.
 # The output directory is not selected; its files are later provenance only.
 out.mkdir(mode=0o755)
 payloads={'configuration.resolved.json':config_raw,'declaration.json':encode(declaration),'stat-census.json':encode(observed)}
 refs={}
 for name,raw in payloads.items():
  path=out/name;write_new(path,raw);refs[name]={'path':str(path),'sha256':digest(raw)}
 provenance={'schema':'promotion_v13_source_resolution_observation_v1','recorded_utc':now(),'driver':self_ref,'role_contract':role_ref,'outputs':refs,'source_metadata_read_pins':dict(sorted(reader.pins.items())),'source_metadata_retained_bytes':reader.total,'fixed_source_metadata_opened_and_hashed':True,'selected_nonmetadata_payload_contents_read':False,'single_advisory_lstat_census_performed':True,'source_and_config_provenance_do_not_select_themselves':True,'selection_exactly_as_returned_by_reviewed_planner':True,'physical_identity_or_current_absence_accepted':False,'generated_history_or_binding_timestamp_emitted':False,'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,'metadata_directory_snapshots_are_not_a_race_free_identity_protocol':True,**FALSE}
 raw=encode(provenance);write_new(out/'provenance.json',raw)
 passed=all(observed[k]for k in ('count_with_generated_history_reservation_within_limit','observed_leaves_within_limit','observed_aggregate_within_limit','necessary_provider_bound_before_history_and_later_controls'))
 print(json.dumps({'source_observation_directory':str(out),'provenance_sha256':digest(raw),'file_count':observed['file_count'],'physical_bytes':observed['physical_bytes'],'necessary_provider_margin_before_history_and_later_controls':observed['necessary_provider_physical_margin_before_history_and_later_controls'],'source_stat_necessary_limits_passed':passed,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
 return 0 if passed else 2

if __name__=='__main__':raise SystemExit(main())
