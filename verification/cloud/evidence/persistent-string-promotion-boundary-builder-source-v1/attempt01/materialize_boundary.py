"""Pure finite V8 boundary materialization. No filesystem, clock or process I/O.

The caller supplies a complete explicit byte map and actual root-owned metadata.
No actual gate is issued by importing this source. Canonical source/leaf identity,
fresh scans, resources, independent review and dispatch remain separate runtime
obligations of the already reviewed V8 guard/outer and root procedure.
"""
import ast
import datetime
import hashlib
import json
import math
from pathlib import PurePosixPath as Path
import re

ROOT='/workspace/conleche-to-hol-rocq'
CLOUD=ROOT+'/verification/cloud'
E=CLOUD+'/evidence'
OUTPUT=E+'/persistent-string-promotion-boundary-bindings-v8'
HISTORY_PATH=OUTPUT+'/post-disposition-history.json'
GATE_PATH=OUTPUT+'/root-one-shot-gate.json'
SOURCES={
 'plan':(CLOUD+'/persistent-string-promotion-launcher-candidate-v8.json','9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e'),
 'guard':(E+'/run-persistent-string-promotion-guard-v8.py','616c17459a62591ea81744115d01c20561ad0ea1bc41264abf94a2236fd20c6b'),
 'outer':(E+'/launch-persistent-string-promotion-actual-v8.py','8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1'),
 'helper':(E+'/persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'),
 'source_root':(CLOUD+'/persistent-string-promotion-recovery-root-source-review-v8.json','51d1bbabe78b622821f8bcbfb7c52722229951f74ffae8905b4684d8cd6b092b'),
 'source_peer':(CLOUD+'/persistent-string-promotion-recovery-independent-source-review-v8.json','3bf72e1d27e121a99942716351c1d6684e07853d96098689c0fddbd480e71d54'),
 'legacy':(E+'/launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),
 'post':(E+'/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'peer':(E+'/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py','cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'),
 'capture':(E+'/hol-remaining100-completed-audit-post-capture-source-v2/capture.py','9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'),
 'archive_outer':(E+'/hol-remaining100-success-preservation-outer-source-v2/launcher.py','d855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949'),
 'archive_recipe':(E+'/hol-remaining100-success-preservation-source-v1/launch-recipe.json','4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'),
 'archive_peer':(CLOUD+'/hol-remaining100-success-preservation-independent-source-review-v2.json','1bfaf8f1ea73d98a3b3bb1d19e42093db770aba93876b6d919507df71ea2333e'),
}
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
BINDING_KEYS=set('schema issuer recorded_utc input_refs auditor_bundle post_disposition_jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids preservation_session verification_session preservation_manifest verification_result parts_manifest archive_representation proof_acceptance full_port_complete'.split())
FALSE={'proof_acceptance':False,'full_port_complete':False}

def require(value,message):
 if not value:raise ValueError(message)
def exact(value,names,label):
 require(type(value)is dict and set(value)==set(names.split() if type(names)is str else names),label+': exact fields')
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def digest(raw):return hashlib.sha256(raw).hexdigest()
def ref(name):
 path,sha=SOURCES[name];return {'path':path,'sha256':sha}
def descriptor(value):
 exact(value,'path sha256','descriptor');p,h=value['path'],value['sha256']
 require(type(p)is str and p.startswith('/') and str(Path(p))==p and '\x00'not in p and '\\'not in p and
         all(x not in ('','.','..')for x in p[1:].split('/')),'canonical explicit file path')
 require(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete SHA256')
 require(p.startswith(ROOT+'/') or p.startswith('/workspace/.proof-native/') or p.startswith('/workspace/.proof-linux/') or
         (p==PYTHON and h==PYTHON_SHA),'finite file domain')
 return value
def strict_json(raw):
 def pairs(rows):
  result={}
  for key,value in rows:
   require(key not in result,'duplicate JSON key');result[key]=value
  return result
 def reject(value):raise ValueError('nonfinite JSON constant')
 def floating(value):
  value=float(value);require(math.isfinite(value),'nonfinite JSON float');return value
 return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def utc(value):
 require(type(value)is str,'UTC text');v=datetime.datetime.fromisoformat(value)
 require(v.utcoffset()==datetime.timedelta(0),'UTC offset');return v
def positive(value,label):
 require(type(value)is int and value>0,label+': positive primitive integer');return value
def false(record):require(all(record[k]is False for k in FALSE),'no acceptance')

class Memory:
 """Authentication of supplied bytes only; makes no physical identity observation."""
 def __init__(self,pins,buffers):
  require(type(pins)is dict and type(buffers)is dict and 0<len(pins)<=8192 and set(pins)==set(buffers),'complete finite supplied map')
  self.pins=dict(pins);self.buffers=dict(buffers);self.files={};self.inputs={};self.total=0
  for p,h in pins.items():
   descriptor({'path':p,'sha256':h});raw=buffers[p]
   require(type(raw)is bytes and len(raw)<=256*2**20,'unchanged per-leaf256MiB cap')
   require(digest(raw)==h,'supplied bytes do not match finite pin: '+p);self.total+=len(raw)
  require(self.total<=2*2**30,'unchanged total2GiB cap')
 def raw(self,value):
  value=descriptor(value);p,h=value['path'],value['sha256']
  require(self.pins.get(p)==h,'required input absent or conflicting: '+p)
  self.files[p]=h;self.inputs[p]=(h,None);return self.buffers[p]
 def bind(self,p,h,retain=True,gate=False):
  raw=self.raw({'path':str(p),'sha256':h});return raw if retain else None
 def read(self,p,h=None):return self.raw({'path':str(p),'sha256':self.pins[str(p)] if h is None else h})
 def file(self,p,h=None):
  h=self.pins[str(p)]if h is None else h;self.read(p,h);return h
 def json(self,p,h=None):return strict_json(self.read(p,h))
 def doc(self,value):return strict_json(self.raw(value))
 def descriptor(self,value):return self.doc(value)
 def map(self,values):
  require(type(values)is dict,'explicit pin map')
  for p,h in values.items():self.raw({'path':p,'sha256':h})
 def lines(self,p):return iter(self.read(p).decode('utf-8').splitlines(keepends=True))
 def add_history(self,history):
  raw=encode(history);h=digest(raw)
  if HISTORY_PATH in self.pins:require(self.pins[HISTORY_PATH]==h and self.buffers[HISTORY_PATH]==raw,'existing history differs from exact construction')
  else:
   require(len(self.pins)<8192 and len(raw)<=256*2**20 and self.total+len(raw)<=2*2**30,'history exceeds unchanged finite limits')
   self.pins[HISTORY_PATH]=h;self.buffers[HISTORY_PATH]=raw;self.total+=len(raw)
  return {'path':HISTORY_PATH,'sha256':h}

def modules(memory):
 result={}
 for name in ('post','peer','capture','helper'):
  value=ref(name);scope={'__name__':'_checked_boundary_'+name,'__file__':value['path']}
  exec(compile(memory.raw(value),value['path'],'exec',dont_inherit=True,optimize=0),scope)
  result['recovery' if name=='helper' else name]=scope
 return result

def retained_pure_functions(memory,post):
 legacy_names=set('parse_proc_stat validate_leader validate_absence prefix_timestamp failed_prefix require integer timestamp failed_native failed_promotion legacy_predecessors failed_promotion_v2 false_flags leader_union exact_leaders collected_pair preserved_v2 hol_precommand completed_prefix_metadata historical_predecessors descriptor preservation_boundary2664 predecessors verify_recipe'.split())
 source=memory.raw(ref('legacy'));tree=ast.parse(source)
 nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in legacy_names]
 require({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==legacy_names,'fixed pure V6 source closure')
 legacy={'Path':Path,'datetime':datetime,'hashlib':hashlib,'json':json,'re':re,
         'strict_json_loads':post['strict_json'],'same_json':post['same']}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned V6 pure predecessor/recipe functions>','exec'),legacy)
 guard_names={'require','strict_json','same_json','v7_bind_base_source_closure'}
 tree=ast.parse(memory.raw(ref('guard')))
 nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in guard_names]
 require({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==guard_names,'fixed pure V8 source-closure functions')
 guard={'Path':Path,'hashlib':hashlib,'json':json,'re':re}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned V8 pure source closure>','exec'),guard)
 return legacy,guard

def source_closure(memory,plan,guard):
 root=memory.doc(ref('source_root'));peer=memory.doc(ref('source_peer'))
 exact(root,'schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete','V8 root source review')
 require(root['schema']=='persistent_string_promotion_recovery_root_source_review_v8' and root['issuer']=='root'
         and root['source_review_passed']is True and root['blocking_findings']==[] and root['execution_authorization']is False,'V8 source clearance')
 false(root);false(peer);require(root['independent_source_review']==ref('source_peer'),'V8 source peer binding')
 required={**plan['source_inputs'],**{ref(k)['path']:ref(k)['sha256']for k in ('plan','guard','outer','source_peer')},
           **{str(Path(CLOUD)/(name+'.py')):h for name,h in guard['HELPERS'].items()}}
 require(type(root['checked_files'])is dict and all(root['checked_files'].get(p)==h for p,h in required.items()),'complete fixed V8 source checked map')
 memory.map(root['checked_files']);memory.map(plan['source_inputs']);memory.file(PYTHON,PYTHON_SHA)
 guard['v7_bind_base_source_closure'](memory)
 return root

def preserved_archive_job(binding,memory,job,checked,legacy):
 """Replay the reviewed archive's pure admission/receipt contract on retained bytes."""
 source=memory.raw(ref('archive_outer'));tree=ast.parse(source)
 names={'require','reference','validate_disposition','validate_receipt'}
 nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
 require({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names,'fixed archive pure contract functions')
 scope={'Path':Path,'datetime':datetime,'json':json}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned archive V2 pure contracts>','exec'),scope)
 recipe=memory.doc(ref('archive_recipe'));outcome=memory.doc(job['outcome']);start=memory.doc(job['launch_start'])
 require(outcome['schema']=='hol_remaining100_success_preservation_outer_outcome_v1' and
         start['schema']=='hol_remaining100_success_preservation_outer_launch_start_v1','exact preservation outer generation')
 require(outcome['source']==start['source']==ref('archive_outer') and outcome['recipe']==start['recipe']==ref('archive_recipe'),
         'exact successful preservation source/recipe')
 require(outcome['root_disposition']==start['root_disposition'] and outcome['root_disposition']['path']==str(scope['REVIEW']),
         'exact preservation operational disposition')
 require(outcome['receipt_refs']==job['receipt_refs'] and len(job['receipt_refs'])==1 and
         outcome['all_command_receipts_listed']is True and outcome['unrecorded_child_group_identity']is False and
         outcome['error']is None and outcome['runner_exit_code']==outcome['outer_exit_code']==0,
         'successful preservation complete receipt/terminal')
 require(outcome['later_history_role']=='ordinary_proof_or_audit' and outcome['compiler_launch_authorized']is False,
         'byte preservation has no compiler authority')
 h={'timestamp':legacy['timestamp'],'same':checked['recovery']['same'],'strict_json':checked['post']['strict_json'],
    'file_bytes':lambda p,d:memory.read(p,d),'leader':legacy['validate_leader']}
 activation=memory.doc(outcome['root_disposition'])
 require(activation['independent_source_review']==ref('archive_peer'),'exact archive V2 independent source review')
 scope['validate_disposition'](activation,SOURCES['archive_outer'][1],h,utc(outcome['started_utc']))
 memory.map(activation['checked_files'])
 receipt=memory.doc(job['receipt_refs'][0])
 scope['validate_receipt'](receipt,recipe,outcome['started_utc'],outcome['finished_utc'],0,h)
 require(receipt['policy']==recipe['policy'] and receipt['expected_outputs']==recipe['expected_output_paths'] and
         set(receipt['outputs'])==set(recipe['expected_output_paths']),'exact archive runner policy/output set')
 require(receipt['leader']['ppid']==outcome['runner_pid'],'preservation receipt names recorded runner parent')
 manifest=memory.doc(binding['preservation_manifest'])
 require(manifest['schema']=='hol_remaining100_successful_generation_preservation_v1' and
         receipt['outputs'].get(manifest['archive']['path'])==manifest['archive']['sha256'],
         'preserved whole digest bound to actual receipt')
 for k in ('all_declared_members_preserved','single_gzip_envelope_crc_size_eof_checked','complete_tar_membership_bytes_metadata_checked',
           'original42729_terminal_still_lost','originals_unchanged','whole_selected_generation_preserved'):
  require(manifest[k]is True,'actual archive report prerequisite '+k)
 for k in ('original_tool_terminal_collected','original_parent_exit_reobserved','external_legacy_payloads_embedded',
           'standalone_full_prior_evidence_closure','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):
  require(manifest[k]is False,'archive report widens scope '+k)
 for k,v in [('original_members',1639),('original_file_count',1518),('original_file_bytes',641464318),
             ('retained_completed_auditor_session',98727),('retained_completed_auditor_exit_code',0),('accepted_HOL_replay_units_unchanged',342)]:
  require(type(manifest[k])is int and manifest[k]==v,'archive report fixed census/scope '+k)
 parent=Path(binding['preservation_manifest']['path']).parent
 before={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
 after={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
 for value in (before,after):require(receipt['outputs'].get(value['path'])==value['sha256'],'inventory output not bound to archive receipt')
 require(memory.doc(before)==memory.doc(after),'archive before/after inventory differs')

def bind_audit_outputs(binding,memory,history,checked,legacy):
 """Bind output bytes to successful ordinary serial audit receipts, not proof acceptance."""
 selected={}
 for key in ('preservation_session','verification_session'):
  sid=positive(binding[key],key);jobs=[j for j in history['jobs']if j['session_id']==sid]
  require(len(jobs)==1 and jobs[0]['exit_code']==0 and jobs[0]['role']=='ordinary_proof_or_audit' and jobs[0]['preservation']is None,
          'required successful preservation/verification serial audit absent')
  selected[key]=jobs[0]
 require(binding['preservation_session']!=binding['verification_session'],'distinct independent byte verification job')
 order=[j['session_id']for j in history['jobs']]
 require(order.index(binding['preservation_session'])<order.index(binding['verification_session']),'verification must follow preservation')
 for key,jobkey in [('preservation_manifest','preservation_session'),('verification_result','verification_session'),('parts_manifest','verification_session')]:
  value=descriptor(binding[key]);document=memory.doc(value);false(document)
  receipts=[memory.doc(r)for r in selected[jobkey]['receipt_refs']]
  require(sum(1 for r in receipts if r.get('outputs',{}).get(value['path'])==value['sha256'])==1,'exact result must be output of one selected actual receipt: '+key)
  require(all(document.get(k) is not True for k in ('compiler_launch_authorized','usable_as_origin','kernel_executed')),'byte result cannot widen authority')
 preserved_archive_job(binding,memory,selected['preservation_session'],checked,legacy)
 return selected

def archive_bytes(binding,memory):
 """Check a finite byte representation only. Never decode an archive or replace a required leaf."""
 value=binding['archive_representation']
 exact(value,'mode whole parts','archive byte representation')
 whole=value['whole'];exact(whole,'path sha256 bytes','whole archive descriptor')
 descriptor({k:whole[k]for k in ('path','sha256')});positive(whole['bytes'],'actual whole bytes')
 manifest=memory.doc(binding['preservation_manifest'])
 require(manifest.get('archive')==whole,'whole descriptor must match actual preserved manifest')
 require(type(value['parts'])is list,'explicit ordered part vector')
 if value['mode']=='whole':
  require(value['parts']==[] and whole['bytes']<=256*2**20,'whole representation must obey same leaf cap')
  raw=memory.raw({k:whole[k]for k in ('path','sha256')});require(len(raw)==whole['bytes'],'whole size differs')
 elif value['mode']=='parts':
  require(bool(value['parts']) and whole['path']not in memory.pins,'parts representation cannot redundantly pin or silently replace required whole')
  total=0;hashed=hashlib.sha256();seen=set()
  for index,part in enumerate(value['parts']):
   exact(part,'path sha256 bytes','ordered part descriptor');descriptor({k:part[k]for k in ('path','sha256')})
   size=positive(part['bytes'],'part bytes');require(size<=50*2**20,'part exceeds50MiB')
   require(part['path']not in seen,'duplicate part path');seen.add(part['path'])
   require(size==min(48*2**20,whole['bytes']-total),'exact ordered48MiB split without zero tail')
   raw=memory.raw({k:part[k]for k in ('path','sha256')});require(len(raw)==size,'part size differs')
   total+=size;hashed.update(raw)
  require(total==whole['bytes'] and hashed.hexdigest()==whole['sha256'],'parts do not reconstruct exact whole bytes')
 else:raise ValueError('explicit whole or parts representation required')
 return {'mode':value['mode'],'whole':whole,'parts':value['parts'],'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False}

def prepare(binding,buffers):
 exact(binding,BINDING_KEYS,'finite root boundary bindings')
 require(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1' and binding['issuer']=='root','root finite binding declaration')
 require(binding['all_jobs_since_disposition_listed']is True and binding['all_command_receipts_listed']is True,'root must explicitly list complete serial history')
 false(binding);utc(binding['recorded_utc'])
 memory=Memory(binding['input_refs'],buffers);checked=modules(memory);h=checked['recovery']
 plan=memory.doc(ref('plan'));require(plan['schema']=='persistent_string_promotion_recovery_source_plan_v8','fixed V8 source plan')
 require(len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()),'source anchors remain inert')
 for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):require(plan[k]is False,'source plan grants no authority')
 legacy,guard=retained_pure_functions(memory,checked['post']);root=source_closure(memory,plan,guard)
 require(utc(root['recorded_utc'])<=utc(binding['recorded_utc']),'binding predates source clearance')
 base=memory.doc(plan['base_plan']);memory.map(base['source_pins']);legacy['verify_recipe'](memory,base)
 previous=legacy['predecessors'](memory,base)
 inputs=h['Inputs'](memory,memory,memory.pins,checked['post']['strict_json']);inputs.all();h['source_reviews'](inputs)
 context=h['bundle_checks'](inputs,binding['auditor_bundle'],checked,legacy,previous)
 history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root','recorded_utc':binding['recorded_utc'],
  'root_disposition':binding['auditor_bundle']['root_disposition'],'all_jobs_since_disposition_listed':True,
  'all_command_receipts_listed':True,'jobs':binding['post_disposition_jobs'],
  'all_known_control_pids':binding['all_known_control_pids'],**FALSE}
 history_ref=memory.add_history(history)
 leaders,pids,last,sessions=h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'])
 bind_audit_outputs(binding,memory,history,checked,legacy);representation=archive_bytes(binding,memory)
 result={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,'history_ref':history_ref,
  'complete_input_refs':dict(memory.pins),'leaders':leaders,'required_absent_pids':pids,
  'latest_history_utc':last.isoformat(),'post_disposition_sessions':sessions,'archive_representation':representation,
  'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,**FALSE}
 return result,memory,checked,legacy,plan,base,previous

def materialize(binding,buffers,issuance):
 """Produce exact gate bytes only from explicit root issuance and completed boundary records."""
 exact(issuance,'schema issuer issued_utc one_shot serial_slot_assigned fresh_root_absence independent_boundary_review proof_acceptance full_port_complete','root issuance')
 require(issuance['schema']=='persistent_string_promotion_v8_root_boundary_issuance_v1' and issuance['issuer']=='root'
         and issuance['one_shot']is True and issuance['serial_slot_assigned']is True,'separate explicit root one-shot issuance')
 false(issuance);utc(issuance['issued_utc'])
 prepared,memory,checked,legacy,plan,base,previous=prepare(binding,buffers)
 for key in ('fresh_root_absence','independent_boundary_review'):memory.raw(issuance[key])
 gate={'schema':'persistent_string_promotion_root_recovery_one_shot_schedule_v7','issuer':'root','issued_utc':issuance['issued_utc'],
  'one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'all_command_receipts_listed':True,
  'plan':ref('plan'),'base_plan':plan['base_plan'],'guard':ref('guard'),'launcher':ref('outer'),
  'recipe_sha256':base['recipe']['sha256'],'expected_request_sha256':base['expected_request_sha256'],
  'concrete_recipe':base['concrete_recipe'],'command_argv':base['command_argv'],'resource_contract':base['resource_contract'],
  'destinations':plan['destinations'],'source_root_review':ref('source_root'),'source_peer_review':ref('source_peer'),
  'input_refs':dict(memory.pins),'auditor_bundle':binding['auditor_bundle'],'post_disposition_history':prepared['history_ref'],
  'fresh_root_absence':issuance['fresh_root_absence'],'independent_boundary_review':issuance['independent_boundary_review'],**FALSE}
 raw=encode(gate);gate_ref={'path':GATE_PATH,'sha256':digest(raw)}
 result=checked['recovery']['validate'](memory,memory,gate,gate_ref,plan,base,previous,legacy,checked)
 return {'schema':'persistent_string_promotion_v8_materialized_boundary_v1','gate':gate,'gate_ref':gate_ref,
  'history':prepared['history'],'history_ref':prepared['history_ref'],'checked_boundary':result,
  'guard_source':ref('guard'),'guard_arguments':[GATE_PATH,gate_ref['sha256']],
  'root_reviewed_exact_buffer_dispatch_still_required':True,
  'actual_guard_invoked':False,'physical_identity_or_current_absence_observed':False,
  'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
