"""Pure held V10 declaration planner. No filesystem/stat/provider/runtime capability."""
import hashlib
import json
import math
import re
from pathlib import PurePosixPath

ROOT='/workspace/conleche-to-hol-rocq'
CLOUD=ROOT+'/verification/cloud'
EVIDENCE=CLOUD+'/evidence'
TEMPLATE={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/configuration.pending.json', 'sha256': 'de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'}
MAX_FILES=16384
MAX_METADATA_LEAF=32*2**20
MAX_METADATA_TOTAL=128*2**20
REVIEW_SLOTS=('downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root')

def _need(value,message):
 if not value:raise ValueError(message)

def _same(a,b):
 if type(a)is not type(b):return False
 if type(b)is dict:return a.keys()==b.keys() and all(_same(a[k],v)for k,v in b.items())
 if type(b)is list:return len(a)==len(b)and all(_same(x,y)for x,y in zip(a,b))
 return a==b

def _descriptor(value):
 _need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor')
 p,h=value['path'],value['sha256']
 _need(type(p)is str and 1<len(p)<=4096 and p.startswith('/')and '\x00'not in p and '\\'not in p and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical absolute path')
 _need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete SHA256')
 return p,h

def _pairs(items):
 out={}
 for k,v in items:
  _need(type(k)is str and k not in out,'unique JSON object keys');out[k]=v
 return out

def _finite_float(text):
 value=float(text)
 _need(math.isfinite(value),'finite JSON floating-point value')
 return value

def _json(raw):
 return json.loads(raw,object_pairs_hook=_pairs,parse_float=_finite_float,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('finite JSON')))

def _initial_forbidden(logical,paths):
 # Concrete consumers embed this binding, directly or through earlier consumer
 # source hashes. Their output/control/source paths belong to later stages.
 _need(type(paths)is dict and set(paths)=={'capture','boundary','writer'},'exact future role paths')
 future={p for role in paths.values()for p in role.values()}
 for p in future:_descriptor({'path':p,'sha256':'0'*64})
 directories={paths[role][key]for role,key in (('capture','ATTEMPT'),('capture','DEST'),('boundary','HERE'),('boundary','OUT'),('writer','ATTEMPT'),('writer','DEST'))}
 directories.update(str(PurePosixPath(paths[role]['SELF']).parent)for role in paths)
 return set(logical)|future|directories|{p+'/'for p in directories}


def _merge(pins,origins,addition,label,forbidden):
 _need(type(addition)is dict,'finite named source map')
 for p,h in addition.items():
  _descriptor({'path':p,'sha256':h})
  _need(p not in forbidden and not any(p.startswith(prefix)for prefix in forbidden if prefix.endswith('/')),'unexpected physical obligation for logical or future path: '+p)
  _need(p not in pins or pins[p]==h,'path/hash conflict: '+p)
  pins[p]=h;origins.setdefault(p,[]).append(label)
 _need(0<len(pins)<MAX_FILES,'one slot reserved for exact generated history')

def _clearance(value,pass_field='source_review_passed'):
 _need(type(value)is dict and value.get(pass_field)is True,'source component clearance')
 _need(value.get('blocking_findings',[])==[],'source blockers')
 _need(all(value.get(k)is False for k in ('proof_acceptance','full_port_complete')),'no proof or full authority')
 _need(value.get('execution_authorization',False)is False,'no operational authorization')
 _need(type(value.get('checked_files'))is dict,'explicit checked source map')
 return value['checked_files']

def derive_declared_selection(configuration,authenticated_metadata):
 """Return declarations only after all six pre-selection static slots are resolved.

 The caller authenticates the resolved configuration and eventually observes every
 selected payload physically. This planner authenticates only supplied bounded
 source/JSON metadata. Later runtime anchors remain pending at their later stages.
 """
 _need(type(configuration)is dict and type(authenticated_metadata)is dict,'explicit configuration and immutable metadata buffers')
 _need(all(type(k)is str and type(v)is bytes and len(v)<=MAX_METADATA_LEAF for k,v in authenticated_metadata.items()),'bounded immutable metadata buffers')
 _need(sum(map(len,authenticated_metadata.values()))<=MAX_METADATA_TOTAL,'bounded source-generation metadata total')
 observed={}
 def raw(value):
  p,h=_descriptor(value);_need(p in authenticated_metadata,'missing authenticated metadata: '+p)
  b=authenticated_metadata[p];_need(hashlib.sha256(b).hexdigest()==h,'metadata SHA256 mismatch: '+p)
  _need(p not in observed or observed[p]==h,'conflicting metadata descriptor');observed[p]=h
  return b
 def doc(value):return _json(raw(value))
 template=doc(TEMPLATE)
 _need(set(configuration)==set(template),'closed source configuration')
 # Only these six external source/clearance descriptors are finalized here.
 fixed_keys=set(template)-{'pending_pre_selection_descriptors'}
 _need(all(_same(configuration[k],template[k])for k in fixed_keys),'fixed source/phase contract unchanged')
 pending=configuration['pending_pre_selection_descriptors']
 _need(type(pending)is dict and set(pending)==set(template['pending_pre_selection_descriptors']),'complete six static slots')
 for value in pending.values():_descriptor(value)
 known=configuration['known_source_anchors']
 _need(type(known)is dict,'fixed known anchors')
 # All supplying records and exact source anchors are retained, without following
 # arbitrary descriptor-shaped JSON or any historical authoring ledger.
 for value in known.values():raw(value)
 for value in pending.values():raw(value)
 projection=doc(known['base_projection']);policy=doc(known['policy'])
 base=projection['physical_input_refs']
 _need(type(base)is dict and len(base)==15311 and projection['physical_file_count']==15311,'exact fixed physical projection size')
 _need(base==policy['required_physical_base'],'policy and fixed physical base equality')
 _need(projection['logical_obligations_pruned']is False and projection['source_or_runtime_activation']is False,'design projection supplies no runtime credit')
 logical=set(policy['G7']['selected_logical_obligations'])|set(policy['whole_representations'])
 _need(len(policy['G7']['selected_logical_obligations'])==1528 and len(policy['whole_representations'])==2,'exact logical representation obligations')
 proposal=doc(known['root_paths_proposal']);paths=proposal['paths']
 forbidden=_initial_forbidden(logical,paths)
 pins={};origins={};_merge(pins,origins,base,'fixed_physical_projection',forbidden)
 _merge(pins,origins,{v['path']:v['sha256']for v in known.values()},'fixed_static_anchor',forbidden)
 _merge(pins,origins,{v['path']:v['sha256']for v in pending.values()},'resolved_static_anchor',forbidden)
 for row in configuration['explicit_source_map_closures']:
  _need(type(row)is dict and set(row)=={'declared_count','descriptor','field','required_pass_field','role'},'closed explicit shallow map authority')
  _need(row['descriptor']==known[row['role']]and row['field']=='checked_files','exact named map authority')
  record=doc(row['descriptor']);addition=_clearance(record,row['required_pass_field'])
  _need(type(row['declared_count'])is int and len(addition)==row['declared_count'],'exact declared source-map count')
  _merge(pins,origins,addition,row['role']+'.checked_files',forbidden)
 for name in REVIEW_SLOTS:
  record=doc(pending[name]);addition=_clearance(record)
  if name.endswith('_root'):_need(record.get('issuer')=='root','root source clearance issuer')
  _merge(pins,origins,addition,name+'.checked_files',forbidden)
 # Bind source/root/peer joins without inventing positive review metadata.
 for source_name,root_name,peer_name in (('downstream_builder','downstream_component_root','downstream_component_peer'),('selection_assembler_source','selection_assembler_source_root','selection_assembler_source_peer')):
  source=known[source_name]if source_name in known else pending[source_name]
  root=doc(pending[root_name]);peer=doc(pending[peer_name])
  _need(root.get('independent_source_review')==pending[peer_name],'root/peer source review join')
  for record in (root,peer):_need(record['checked_files'].get(source['path'])==source['sha256'],'review checks exact source')
 history=doc(known['prefix_history']);vectors=doc(known['prefix_vectors'])
 # These exact immutable bytes were already independently reviewed; no receipt,
 # archive, process, current history or absence replay is performed here.
 _need(configuration['history']=={'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704},'fixed historical prefix declaration')
 _need(all(pins.get(p)==h for p,h in base.items()),'every initial physical obligation retained')
 _need(all(pins.get(p)==h for p,h in observed.items()if p!=TEMPLATE['path']),'every observed authority retained')
 # Template is source provenance, and is charged as an explicit static input.
 _merge(pins,origins,{TEMPLATE['path']:TEMPLATE['sha256']},'fixed_selection_contract',forbidden)
 return {'schema':'promotion_v13_initial_physical_selection_declaration_v1','input_refs':dict(sorted(pins.items())),'origins':{p:origins[p]for p in sorted(origins)},'file_count':len(pins),'base_file_count':15311,'authenticated_source_metadata':dict(sorted(observed.items())),'physical_bytes':None,'generated_history':None,'binding_recorded_utc':None,'exact_payload_contents_hashed':False,'payload_stat_census_performed':False,'all_later_controls_counted':False,'complete_phase_budget_admitted':False,'concrete_runtime_binding_emitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
