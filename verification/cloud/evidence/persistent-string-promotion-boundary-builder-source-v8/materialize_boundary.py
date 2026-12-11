"""Pure finite V9 boundary materialization. No filesystem, clock or process I/O.

The caller supplies a complete explicit byte map and actual root-owned metadata.
No actual gate is issued by importing this source. Canonical source/leaf identity,
fresh scans, resources, independent review and dispatch remain separate runtime
obligations of the already reviewed V9 guard/outer and root procedure.
"""
import ast
import base64
import datetime
import hashlib
import json
import math
from pathlib import PurePosixPath as Path
import re
import stat

ROOT='/workspace/conleche-to-hol-rocq'
CLOUD=ROOT+'/verification/cloud'
E=CLOUD+'/evidence'
OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v10'
HISTORY_PATH=OUTPUT+'/post-disposition-history.json'
GATE_PATH=OUTPUT+'/root-one-shot-gate.json'
SOURCES = {'plan': ('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v13.json', '0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498'), 'guard': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/run-persistent-string-promotion-guard-v13.py', '582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1'), 'outer': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/launch-persistent-string-promotion-actual-v13.py', 'ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330'), 'helper': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py', 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'), 'source_root': ('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-recovery-root-source-review-v13.json', '19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'), 'source_peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-recovery-independent-source-review-v13.json', '6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'), 'observed_input_closure': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py', '912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'), 'legacy': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/launch-persistent-string-promotion-actual-v6.py', '15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'), 'post': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py', '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'), 'peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py', 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'), 'capture': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py', '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'), 'archive_outer': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2/launcher.py', 'd855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949'), 'archive_recipe': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1/launch-recipe.json', '4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'), 'archive_peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-preservation-independent-source-review-v2.json', '1bfaf8f1ea73d98a3b3bb1d19e42093db770aba93876b6d919507df71ea2333e'), 'portable_worker': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-source-v2/worker.py', '7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'), 'portable_factory': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-source-v2/make-recipe.py', '19d21ec0eecb3b2ad97a3f12e8fc58150c8c08fd90733d8aecd5c0ac1e4f64b7'), 'portable_outer': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v2/launcher.py', 'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'), 'portable_history_guard': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/guard-hol-remaining100-completed-audit-v3.py', '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'), 'portable_source_root': ('/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-portable-root-source-review-v2.json', 'c3cab13ca841247a8b399507f13dc699d023b5a561f8b613463b3023f96f0a71'), 'portable_source_peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-portable-independent-source-review-v2.json', 'bd705e2085a988691c5ac6e47e221e09185c63a58a1a2a1b9dc06dc9749540f9'), 'portable_outer_template': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v2/outer-command-template.json', '7c648505dafa0c0af7b739eb85077069f4e5f73f6b4fd2e31aa402d0cc4ae72e'), 'precommand_failure_controls': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v2/precommand-failure-controls.json', '06da30cb0ac9a2268e3a9f72359f5088e2f9bbf3bd46dca554fc6e12d33edf51'), 'portable_outer_peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-portable-outer-independent-source-review-v2.json', '91c51b57b455a61e2f5ba784e21018b1d50ddd3da3d44c8ee4693dc91e1c7ef5'), 'source_migration': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/source_migration.py', 'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'), 'prepared_context': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-prepared-context-source-v1/prepared_context_v2.py', '6645730c9a5a6d80e4a24825b463402ebb3782eda82f3b37fd275e87fbe17dca'), 'prepared_context_root': ('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-prepared-context-root-source-review-v2.json', '0363f08e579b91f3fed0f6f83e6e951363bd88f7b12d3ece3f13d4dfc46a01dc'), 'prepared_context_peer': ('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-phase-buffer-budget-independent-v1/prepared-context-review-v2.json', 'b6ca2c795bf06d55a0d4b8fe9dd68fc5fba3a862454bf82fa4106b3417897f59')}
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
  require(type(pins)is dict and type(buffers)is dict and 0<len(pins)<=16384 and set(pins)==set(buffers),'complete finite supplied map')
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
   require(len(self.pins)<16384 and len(raw)<=256*2**20 and self.total+len(raw)<=2*2**30,'history exceeds unchanged finite limits')
   self.pins[HISTORY_PATH]=h;self.buffers[HISTORY_PATH]=raw;self.total+=len(raw)
  return {'path':HISTORY_PATH,'sha256':h}

class RetainedSnapshot:
 """Independent lexical retained-byte observations; no physical path observation.

 Memory authenticates canonical supplied buffers. This separate files dict
 records only explicit completed snapshot reads under their lexical labels.
 bind authenticates its permitted label but does not manufacture a file read.
 Canonical Python must be explicitly read before the shared V9 alias closure.
 """
 PYTHON_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
 def __init__(self,memory):self.memory=memory;self.files={}
 def _bytes(self,p,expected=None):
  p=str(p)
  if p==self.PYTHON_ALIAS:
   require(expected is None or type(expected)is str and expected==PYTHON_SHA,'exact legacy Python alias expected digest')
   require(self.memory.pins.get(PYTHON)==PYTHON_SHA,'canonical pinned Python buffer required for legacy alias')
   raw=self.memory.read(PYTHON,PYTHON_SHA);h=PYTHON_SHA
  else:
   raw=self.memory.read(p,expected);h=self.memory.pins[p]
  require(type(raw)is bytes and digest(raw)==h,'retained snapshot buffer differs from canonical pin')
  return raw,h
 def _observe(self,p,h):
  p=str(p);require(p not in self.files or self.files[p]==h,'retained lexical observation differs')
  self.files[p]=h
 def bind(self,p):
  p=str(p);self._bytes(p)
  return Path(p),Path(PYTHON if p==self.PYTHON_ALIAS else p)
 def read(self,p,expected=None,retain=True):
  raw,h=self._bytes(p,expected);self._observe(p,h);return raw if retain else h
 def file(self,p,expected=None):return self.read(p,expected,retain=False)
 def json(self,p,expected=None):return strict_json(self.read(p,expected))
 def lines(self,p):
  raw,h=self._bytes(p);start=0
  while start<len(raw):
   end=raw.find(b'\n',start);end=len(raw) if end<0 else end+1
   yield raw[start:end].decode('utf-8');start=end
  self._observe(p,h)

def prepared_snapshot(memory):
 """Retrieve the exact completed lexical view carried by this preparation."""
 snapshot=getattr(memory,'_prepared_snapshot',None)
 anchor=getattr(memory,'_prepared_snapshot_identity',None)
 observed=getattr(memory,'_prepared_snapshot_observations',None)
 require(type(snapshot)is RetainedSnapshot and snapshot.memory is memory and type(snapshot.files)is dict and
         snapshot.files is not memory.files,'exact independently observed prepared snapshot')
 require(type(anchor)is tuple and len(anchor)==2 and anchor[0]is snapshot and anchor[1]is snapshot.files,
         'prepared snapshot object or observation dictionary replaced')
 require(type(observed)is dict and observed is not snapshot.files and observed is not memory.files and
         snapshot.files==observed,'prepared lexical observation map changed or copied view replaced')
 require(snapshot.files.get(PYTHON)==PYTHON_SHA and
         snapshot.files.get(RetainedSnapshot.PYTHON_ALIAS)==PYTHON_SHA,
         'prepared view must retain explicit canonical and legacy alias observations')
 return snapshot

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
 require({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==guard_names,'fixed pure V9 source-closure functions')
 guard={'Path':Path,'hashlib':hashlib,'json':json,'re':re,'math':math}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned V9 pure source closure>','exec'),guard)
 # Select the exact shared outer predicate; no outer preflight or physical I/O runs.
 closure_constants={'V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA'}
 def closure_nodes(raw):
  return [n for n in ast.parse(raw).body if
   isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in closure_constants
   or isinstance(n,ast.FunctionDef) and n.name=='v9_validate_observed_input_closure']
 nodes=closure_nodes(memory.raw(ref('outer')));standalone=closure_nodes(memory.raw(ref('observed_input_closure')))
 require(len(nodes)==4 and {n.targets[0].id for n in nodes if isinstance(n,ast.Assign)}==closure_constants and
         sum(isinstance(n,ast.FunctionDef) for n in nodes)==1,'exact V9 shared closure selection')
 require([ast.dump(n,include_attributes=False) for n in nodes]==[ast.dump(n,include_attributes=False) for n in standalone],
         'shared outer closure differs from reviewed standalone source')
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned V9 observed-input closure>','exec'),legacy)
 require(legacy['V9_PYTHON_ALIAS']==RetainedSnapshot.PYTHON_ALIAS and legacy['V9_PYTHON_CANONICAL']==PYTHON and
         legacy['V9_PYTHON_SHA']==PYTHON_SHA,'exact shared closure Python constants')
 # Select the exact embedded source migration in both physical interfaces.
 migration_tree=ast.parse(memory.raw(ref('source_migration')))
 migration_nodes=[n for n in migration_tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
 migration_names={n.name for n in migration_nodes if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 migration_constants={n.targets[0].id for n in migration_nodes if isinstance(n,ast.Assign)}
 for key,target in [('outer',legacy),('guard',guard)]:
  selected=[n for n in ast.parse(memory.raw(ref(key))).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in migration_names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in migration_constants]
  require([ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in migration_nodes],'exact V13 embedded migration source differs')
  exec(compile(ast.Module(body=selected,type_ignores=[]),'<pinned V13 historical/current source migration>','exec'),target)
 return legacy,guard

def source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance):
 root=memory.doc(ref('source_root'));peer=memory.doc(ref('source_peer'))
 exact(root,'schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete','V9 root source review')
 require(root['schema']=='persistent_string_promotion_recovery_root_source_review_v13' and root['issuer']=='root'
         and root['source_review_passed']is True and root['blocking_findings']==[] and root['execution_authorization']is False,'V9 source clearance')
 false(root);false(peer);require(root['independent_source_review']==ref('source_peer'),'V9 source peer binding')
 required={**plan['source_inputs'],**{ref(k)['path']:ref(k)['sha256']for k in ('plan','guard','outer','source_peer','prepared_context','prepared_context_root','prepared_context_peer')},
           **{str(Path(CLOUD)/(name+'.py')):h for name,h in guard['HELPERS'].items()}}
 require(type(root['checked_files'])is dict and all(root['checked_files'].get(p)==h for p,h in required.items()),'complete fixed V9 source checked map')
 memory.map(root['checked_files']);memory.map(plan['source_inputs']);memory.file(PYTHON,PYTHON_SHA)
 # Only the original V7 base closure uses both historical old-source views.
 guard['v7_bind_base_source_closure'](guard['V10HistoricalSourceView'](
     guard['V11PoolHistoricalSourceView'](guard['V12PoolHistoricalSourceView'](guard['V13PreparationHistoricalSourceView'](memory,'bound',preparation_provenance),'bound',new_pool_provenance),'bound',pool_provenance),'bound',loop_provenance))
 return root

def runner_policy(receipt,recipe):
 value=receipt['policy'];expected=recipe['policy']
 exact(value,'timeout_seconds rss_cap_bytes reserve_bytes sampling_seconds admission live warning','actual runner policy')
 for key in ('timeout_seconds','rss_cap_bytes','reserve_bytes','sampling_seconds'):
  require(type(value[key])in (int,float) and math.isfinite(value[key]) and value[key]==expected[key],
          'actual runner bound differs: '+key)
 require(value['admission']=='headroom >= RSS cap + reserve' and
         value['live']=='headroom >= reserve; summed process-group RSS <= cap' and
         value['warning']=='sampling is not an allocation reservation or hard cgroup limit','fixed runner policy scope')
 require(expected['lock']=='/workspace/.proof-linux/proof.lock','fixed serial proof lock')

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
         outcome['error']is None and type(outcome['runner_exit_code'])is int and type(outcome['outer_exit_code'])is int and
         outcome['runner_exit_code']==outcome['outer_exit_code']==0,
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
 runner_policy(receipt,recipe)
 require(receipt['expected_outputs']==recipe['expected_output_paths'] and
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

def bind_audit_outputs(binding,memory,history,checked,legacy,representation_provider):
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
 portable_decoder_job(binding,memory,selected,checked,legacy,representation_provider)
 return selected

def portable_pure(memory):
 """Only exact frozen worker/factory and selected pure metadata predicates."""
 worker=memory.raw(ref('portable_worker'))
 factory={'__name__':'_checked_portable_factory','__file__':SOURCES['portable_factory'][0]}
 exec(compile(memory.raw(ref('portable_factory')),factory['__file__'],'exec',dont_inherit=True,optimize=0),factory)
 w=factory['worker_functions'](worker)
 names={'strict_json','collection_functions','validate_collection','validate_terminal','validate_expected',
        'require','integer','leader','parse_fresh_proc_stat','validate_control_identity'}
 tree=ast.parse(worker);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
 require({n.name for n in nodes}==names,'exact portable pure metadata/terminal functions')
 w.update(hashlib=hashlib,json=json,math=math,base64=base64,stat=stat,PurePosixPath=Path)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned portable pure metadata checks>','exec'),w)
 fields={}
 for name in ('report','manifest'):
  nodes=[n.value for n in ast.walk(tree)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets)
         and isinstance(n.value,ast.Dict)]
  require(len(nodes)==1 and all(isinstance(k,ast.Constant)and type(k.value)is str for k in nodes[0].keys),'exact source-produced portable fields')
  fields[name]=set(k.value for k in nodes[0].keys)
 return factory,w,fields

def portable_report_relation(binding,memory,selected,recipe,decoder_binding,decoder_ref,w,fields,expected_bytes):
 report=memory.doc(binding['verification_result']);parts=memory.doc(binding['parts_manifest'])
 exact(report,fields['report'],'complete independent decoder report');exact(parts,fields['manifest'],'complete portable parts manifest')
 require(report['schema']=='hol_remaining100_success_portable_independent_archive_verification_v1' and
         parts['schema']=='hol_remaining100_success_portable_parts_manifest_v1','exact decoder result schemas')
 whole=decoder_binding['archive'];producer=memory.doc(binding['preservation_manifest'])
 for value in (report,parts):
  require(value['binding']==decoder_ref and value['producer_receipt']==decoder_binding['producer_receipt'] and
          value['producer_tool_collection']==decoder_binding['tool_collection'],'portable report actual producer/binding relation')
  for key in ('original_archive_unchanged','original42729_terminal_still_lost'):require(value[key]is True,'portable report checked prerequisite '+key)
  for key in ('standalone_full_prior_evidence_closure','original_tool_terminal_collected','original_parent_exit_reobserved',
              'kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):
   require(value[key]is False,'portable report exceeds authority '+key)
  require(w['same'](value['external_legacy_payloads'],w['EXTERNAL']),'portable external legacy byte dependency changed')
 for key in ('single_gzip_crc_size_eof_and_no_trailing_member','every_tar_member_kind_metadata_and_payload_verified'):
  require(report[key]is True,'independent decoder completion '+key)
 require(report['original_member_paths_opened']is False and report['archive_extracted']is False,'independent decoder scope')
 require(type(report['accepted_HOL_replay_units_unchanged'])is int and report['accepted_HOL_replay_units_unchanged']==342,'unchanged mathematical scope')
 template=memory.json(w['OUTER_TEMPLATE'],w['SOURCE_PINS'][str(w['OUTER_TEMPLATE'])])
 pins=w['validate_binding'](decoder_binding,template);pins[decoder_ref['path']]=decoder_ref['sha256']
 require(report['retained_metadata_and_source_pins']==pins,'exact independent decoder input observation map')
 before=report['archive_before'];after=report['archive_after']
 exact(before,{'path','kind','sha256',*w['STAT_KEYS']},'complete archive identity')
 require(w['same'](before,after) and before['path']==whole['path'] and before['sha256']==whole['sha256'] and before['kind']=='file' and
         before['size']==whole['bytes'],'archive before/after exact identity and hash')
 require(all(type(before[k])is int and before[k]>=0 for k in w['STAT_KEYS']) and
         stat.S_ISREG(before['mode']) and before['nlink']==1,'ordinary exclusive archive identity')
 tar=report['tar'];exact(tar,'members file_bytes last_payload_end','complete tar result')
 require(type(tar['members'])is int and tar['members']==producer['members']==1645 and
         type(tar['file_bytes'])is int and tar['file_bytes']==expected_bytes,'full decoded member/byte census')
 for key in ('gzip_inflated_bytes','terminal_zero_padding_bytes'):positive(report[key],'decoder '+key)
 positive(tar['last_payload_end'],'last tar payload end')
 require(tar['last_payload_end']%512==0 and report['gzip_inflated_bytes']%10240==0 and
         report['gzip_inflated_bytes']-tar['last_payload_end']==report['terminal_zero_padding_bytes']==producer['tar_end_zero_padding_bytes'] and
         1024<=report['terminal_zero_padding_bytes']<=11264,'exact actual tar/gzip/padding relation')
 require(parts['archive_name']==w['ARCHIVE'].name and w['same'](parts['original_archive'],whole) and
         parts['producer_manifest']==binding['preservation_manifest'],'portable whole/producer identity')
 require(type(parts['part_target_bytes'])is int and parts['part_target_bytes']==48*2**20 and
         type(parts['part_ceiling_bytes'])is int and parts['part_ceiling_bytes']==50*2**20,'unchanged portable part bounds')
 expected_verification={'name':'independent-verification.json','sha256':binding['verification_result']['sha256']}
 require(parts['verification']==expected_verification and binding['verification_result']['path']==str(w['OUT']/'independent-verification.json') and
         binding['parts_manifest']['path']==str(w['OUT']/'parts-manifest.json'),'exact verification output relation')
 concatenation=parts['concatenation'];exact(concatenation,'bytes sha256 materialized_combined_copy','complete concatenation result')
 require(type(concatenation['bytes'])is int and concatenation['bytes']==whole['bytes'] and
         concatenation['sha256']==whole['sha256'] and concatenation['materialized_combined_copy']is False,'exact ordered concatenation claim')
 require(parts['reconstruction']=='Concatenate exactly the listed part names in index order; verify the full byte count and SHA256 before use.','source-produced reconstruction instruction')
 sizes=w['part_sizes'](whole['bytes']);require(type(parts['parts'])is list and len(parts['parts'])==len(sizes),'exact dynamic part count')
 receipt=memory.doc(selected['verification_session']['receipt_refs'][0]);normalized=[]
 for index,(part,size)in enumerate(zip(parts['parts'],sizes)):
  exact(part,'index name bytes sha256','portable part row')
  require(type(part['index'])is int and part['index']==index and type(part['bytes'])is int and part['bytes']==size,
          'strict indexed part byte bounds')
  name=w['ARCHIVE'].name+'.part-'+str(index).zfill(3);require(part['name']==name,'exact ordered part basename')
  value={'path':str(w['OUT']/name),'sha256':part['sha256']};descriptor(value)
  require(receipt['outputs'].get(value['path'])==value['sha256'],'part digest must be recorded decoder output')
  normalized.append({**value,'bytes':size})
 if binding['archive_representation']['mode']=='parts':
  require(binding['archive_representation']['parts']==normalized,'selected byte representation differs from verified parts manifest')
 outcome=memory.doc(selected['verification_session']['outcome'])
 require(utc(outcome['started_utc'])<=utc(report['recorded_utc'])<=utc(outcome['finished_utc']), 'verification report outside its command interval')

def portable_source_reviews(memory):
 root=memory.doc(ref('portable_source_root'));peer=memory.doc(ref('portable_source_peer'))
 require(root['schema']=='hol_remaining100_success_portable_root_source_review_v2' and root['issuer']=='root' and
         root['source_review_passed']is True and root['blocking_findings']==[] and root['execution_authorization']is False,
         'exact decoder V2 root source clearance')
 false(root);false(peer)
 require(root['independent_source_review']==ref('portable_source_peer') and peer['source_review_passed']is True,
         'exact decoder V2 independent source clearance')
 require(peer['schema']=='hol_remaining100_success_portable_independent_source_review_v2' and
         peer['status']=='source_review_passed_no_remaining_identified_blocker' and
         all(v[k]is False for v in (root,peer)for k in ('execution_authorization','compiler_launch_authorized')),
         'decoder source clearance grants no execution authority')
 require(type(root['checked_files'])is dict and all(root['checked_files'].get(ref(k)['path'])==ref(k)['sha256']
         for k in ('portable_worker','portable_factory','portable_source_peer')),'complete decoder source checked map')
 memory.map(root['checked_files'])

def precommand_failure_contract(value,whitelist,jobs,recorded_utc):
 """A collected zero-child refusal is retained control evidence, never a job."""
 exact(value,'''actual_archive_history_unchanged_since72360 actual_exit_code actual_terminal_collected actual_tool_chunk
 archive_decoder_started checked_files command_child_spawned compiler_launch_authorized failed_activation_and_request_will_not_be_reused
 fresh_serial_admission_still_required full_port_complete issuer missing_required_pins observed_absent_destinations
 process_or_resource_scan_performed proof_acceptance receipt_created recorded_utc required_recovery root_cause schema session_id
 source_v1_remains_clear status trace_source_line validation_precedes_output_mkdir_and_popen''','exact retained precommand disposition')
 require(value['schema']=='hol_remaining100_success_portable_precommand_failure_root_disposition_v1' and value['issuer']=='root' and
         value['status']=='collected_precommand_activation_refusal_preserved','root retained precommand disposition')
 require(type(value['actual_exit_code'])is int and value['actual_exit_code']==1 and value['actual_tool_chunk']=='804e7a' and
         value['session_id']is None,'direct failed precommand terminal identity')
 for key in ('actual_archive_history_unchanged_since72360','actual_terminal_collected','failed_activation_and_request_will_not_be_reused',
             'fresh_serial_admission_still_required','source_v1_remains_clear','validation_precedes_output_mkdir_and_popen'):
  require(value[key]is True,'retained precommand prerequisite '+key)
 for key in ('archive_decoder_started','command_child_spawned','compiler_launch_authorized','process_or_resource_scan_performed',
             'receipt_created','proof_acceptance','full_port_complete'):
  require(value[key]is False,'precommand refusal has no child or proof authority '+key)
 require(type(value['checked_files'])is dict and len(value['checked_files'])==11 and
         value['checked_files']==whitelist['checked_files'],'complete exact precommand control whitelist')
 failed_collection=E+'/hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json'
 require(type(jobs)is list and all(job['collection']['path']!=failed_collection for job in jobs),
         'precommand refusal cannot be fabricated as a command history job')
 require(utc(value['recorded_utc'])<=utc(recorded_utc),'boundary predates retained precommand refusal')
 return value

def precommand_failure(memory,jobs,recorded_utc):
 whitelist=memory.doc(ref('precommand_failure_controls'))
 exact(whitelist,'schema root_disposition checked_files proof_acceptance full_port_complete','precommand source/control whitelist')
 require(whitelist['schema']=='persistent_string_promotion_boundary_precommand_control_whitelist_v1','fixed precommand whitelist schema')
 false(whitelist)
 value=memory.doc(whitelist['root_disposition'])
 precommand_failure_contract(value,whitelist,jobs,recorded_utc)
 memory.map(whitelist['checked_files'])
 return value

def portable_outer_pure(memory,w,checked,legacy):
 """Replay frozen outer predicates with authenticated byte access only."""
 names={'require','reference','validate_disposition','validate_retained_absence','history_reference','validate_history','validate_receipt'}
 tree=ast.parse(memory.raw(ref('portable_outer')))
 nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
 require({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names,'exact portable outer pure contract functions')
 outer={'Path':Path,'datetime':datetime,'json':json,'re':re}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned portable outer pure contracts>','exec'),outer)
 names={'require','integer','leader','identity_key','parse_observation','parse_fresh_proc_stat','timestamp'}
 tree=ast.parse(memory.raw(ref('portable_history_guard')))
 nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
 require({n.name for n in nodes}==names,'exact portable historical identity predicates')
 h={'datetime':datetime,'re':re}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned portable history guard pure contracts>','exec'),h)
 h.update(same=checked['recovery']['same'],strict_json=checked['post']['strict_json'],
          file_bytes=lambda p,d:memory.read(p,d),lexical=w['lexical'])
 return outer,h

def portable_collection(memory,job,start,outcome,recipe,post):
 collection=memory.doc(job['collection'])
 require(job['collection']['path']==E+'/hol-remaining100-success-portable-root-launch-v2/tool-terminal-collection.json' and
         collection['schema']==job['collection_schema']=='hol_remaining100_success_portable_actual_tool_terminal_collection_v1' and
         job['outcome_schema']=='hol_remaining100_success_portable_outer_outcome_v1','fixed actual decoder collection schema/path')
 template=memory.doc(ref('portable_outer_template'));argv=list(template['argv'])
 require(argv[-1]is None,'inert decoder outer activation slot')
 argv[-1]=outcome['root_disposition']['sha256']
 require(start['command_argv']==recipe['runner_command_argv'] and start['cwd']==ROOT,'decoder launch runner command/cwd')
 # This schema adapter preserves every actual call, argument and return byte.
 adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
 post['validate_collection'](adapted,argv,outcome)

def portable_runner_terminal(memory,job,outcome,recipe,receipt,outer):
 transcript=outcome['runner_combined_output']
 exact(transcript,'path exists byte_count sha256 encoding data','complete decoder runner transcript')
 require(transcript['path']==str(outer['OUT']/'runner-combined-output.bin') and transcript['exists']is True and
         transcript['encoding']=='base64' and type(transcript['data'])is str,'exact decoder runner transcript identity')
 raw=memory.raw({k:transcript[k]for k in ('path','sha256')})
 require(type(transcript['byte_count'])is int and transcript['byte_count']==len(raw) and
         base64.b64encode(raw).decode('ascii')==transcript['data'],'exact complete runner stdout bytes')
 report=strict_json(raw);exact(report,'attempt status failure','complete decoder runner terminal')
 attempt=Path(report['attempt'])
 require(str(attempt)==report['attempt'] and attempt.parent==Path(recipe['job_evidence_root']) and
         re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}',attempt.name)is not None and
         job['receipt_refs'][0]['path']==str(attempt/'receipt.json'),'exact single decoder receipt attempt')
 require(report['status']==receipt['status']=='command_passed_not_proof_accepted' and
         report['failure']is receipt['failure']is None,'runner stdout/receipt successful terminal agreement')
 require(outcome['direct_tool_terminal_collected']is False and outcome['root_terminal_verification']is None,
         'outer cannot replace actual collected terminal')

def portable_decoder_job(binding,memory,selected,checked,legacy,representation_provider):
 factory,w,fields=portable_pure(memory);job=selected['verification_session'];producer_job=selected['preservation_session']
 outcome=memory.doc(job['outcome']);start=memory.doc(job['launch_start'])
 outer,h=portable_outer_pure(memory,w,checked,legacy)
 require(outcome['schema']=='hol_remaining100_success_portable_outer_outcome_v1' and
         start['schema']=='hol_remaining100_success_portable_outer_launch_start_v1','exact decoder outer schemas')
 require(outcome['source']==start['source']==ref('portable_outer'),'fixed reviewed independent decoder outer')
 require(outcome['recipe']==start['recipe']==outer['reference'](outer['RECIPE'],outer['RECIPE_SHA']),
         'independent decoder concrete recipe identity')
 portable_source_reviews(memory)
 require(outcome['root_disposition']==start['root_disposition'] and outcome['root_disposition']['path']==str(outer['REVIEW']),
         'exact independent decoder operational disposition')
 activation=memory.doc(outcome['root_disposition'])
 failure=precommand_failure(memory,binding['post_disposition_jobs'],activation['issued_utc'])
 require(utc(memory.doc(producer_job['outcome'])['finished_utc'])<=utc(failure['recorded_utc']),
         'selected archive predates its retained precommand refusal disposition')
 require(activation['independent_source_review']==ref('portable_outer_peer'),'fixed outer source peer')
 outer['validate_disposition'](activation,SOURCES['portable_outer'][1],h,utc(outcome['started_utc']))
 memory.map(activation['checked_files'])
 history=memory.json(outer['HISTORY'],outer['HISTORY_SHA']);outer['validate_history'](history,h)
 require(history['archive_receipt']==producer_job['receipt_refs'][0] and
         history['archive_outer_outcome']==producer_job['outcome'] and history['archive_tool_collection']==producer_job['collection'],
         'decoder operational history selects the same preserved archive job')
 require(utc(history['recorded_utc'])<=utc(activation['issued_utc'])<=utc(outcome['started_utc']),
         'decoder activation must follow complete pinned history')
 recipe=memory.doc(outcome['recipe']);decoder_ref=recipe['binding'];decoder_binding=memory.doc(decoder_ref)
 expected=factory['make_recipe'](memory.raw(ref('portable_worker')),decoder_binding,decoder_ref['sha256'])
 require(checked['recovery']['same'](recipe,expected),'exact pure decoder concrete recipe')
 require(len(recipe['exact_input_sha256'])==outer['EXPECTED_INPUT_COUNT'] and
         recipe['worker']==ref('portable_worker') and recipe['runner']==outer['reference'](outer['RUNNER'],outer['RUNNER_SHA']),
         'fixed concrete decoder source/input census')
 scope=representation_provider.open_whole_map('mat.portable_decoder_job.recipe_inputs',outcome['recipe'],recipe['exact_input_sha256'])
 for path,pinned_sha in recipe['exact_input_sha256'].items():
  if path in scope.represented_refs:scope.file(path,pinned_sha)
  else:memory.file(path,pinned_sha)
 scope.finish()
 require(decoder_binding['producer_receipt']==producer_job['receipt_refs'][0] and decoder_binding['tool_collection']==producer_job['collection'] and
         decoder_binding['outer_outcome']==producer_job['outcome'] and decoder_binding['producer_manifest']==binding['preservation_manifest'],
         'independent decoder must verify the selected actual archive job')
 require(decoder_binding['archive']==binding['archive_representation']['whole'],'same selected actual whole bytes')
 template=memory.json(w['OUTER_TEMPLATE'],w['SOURCE_PINS'][str(w['OUTER_TEMPLATE'])])
 pins=w['validate_binding'](decoder_binding,template)
 for p,pinned_sha in pins.items():
  if p!=str(w['ARCHIVE']):memory.file(p,pinned_sha)
 values={key:memory.doc(decoder_binding[key])for key in (*w['FIXED_REFS'],'producer_receipt')if key!='outer_transcript'}
 w['validate_terminal'](decoder_binding,values,memory.raw(decoder_binding['outer_transcript']),memory.doc(ref('archive_recipe')),checked['post'])
 require(values['inventory_before']==values['inventory_after'],'independently bound inventories differ')
 expected_bytes=w['validate_expected'](values['inventory_before'],values['producer_manifest'],decoder_binding,
    memory.json(w['BASE_INVENTORY'],w['SOURCE_PINS'][str(w['BASE_INVENTORY'])]),
    memory.json(w['PLAN'],w['SOURCE_PINS'][str(w['PLAN'])]))
 require(outcome['receipt_refs']==job['receipt_refs'] and len(job['receipt_refs'])==1 and outcome['all_command_receipts_listed']is True and
         outcome['unrecorded_child_group_identity']is False and outcome['error']is None and
         type(outcome['runner_exit_code'])is int and type(outcome['outer_exit_code'])is int and
         outcome['runner_exit_code']==outcome['outer_exit_code']==0,'complete independent decoder receipt')
 require(outcome['later_history_role']=='ordinary_proof_or_audit' and outcome['compiler_launch_authorized']is False,
         'independent decoding has no compiler authority')
 portable_collection(memory,job,start,outcome,recipe,checked['post'])
 receipt=memory.doc(job['receipt_refs'][0]);outer['validate_receipt'](receipt,recipe,outcome['started_utc'],outcome['finished_utc'],0,h)
 runner_policy(receipt,recipe)
 require(checked['recovery']['same'](receipt['command'],recipe['worker_command_argv']) and
         checked['recovery']['same'](receipt['inputs'],recipe['exact_input_sha256']) and
         receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['outputs'])==set(recipe['expected_output_paths']) and
         receipt['cwd']==ROOT and receipt['executable']==recipe['python'],
         'complete independent decoder command/input/output recipe')
 require(receipt['leader']['ppid']==outcome['runner_pid'],'independent decoder receipt parent names runner')
 portable_runner_terminal(memory,job,outcome,recipe,receipt,outer)
 portable_report_relation(binding,memory,selected,recipe,decoder_binding,decoder_ref,w,fields,expected_bytes)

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
 # The inert source must reject before constructing Memory until both review pins are finalized.
 for key in ('source_root','source_peer'):descriptor(ref(key))
 exact(binding,BINDING_KEYS,'finite root boundary bindings')
 require(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1' and binding['issuer']=='root','root finite binding declaration')
 require(binding['all_jobs_since_disposition_listed']is True and binding['all_command_receipts_listed']is True,'root must explicitly list complete serial history')
 false(binding);utc(binding['recorded_utc'])
 memory=Memory(binding['input_refs'],buffers);snapshot=RetainedSnapshot(memory)
 # Mirror the actual outer's explicit canonical interpreter observation before imports.
 snapshot.file(PYTHON,PYTHON_SHA)
 checked=modules(memory);h=checked['recovery']
 plan=memory.doc(ref('plan'));require(plan['schema']=='persistent_string_promotion_recovery_source_plan_v13','fixed V9 source plan')
 require(len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()),'source anchors remain inert')
 for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):require(plan[k]is False,'source plan grants no authority')
 legacy,guard=retained_pure_functions(memory,checked['post'])
 loop_provenance=legacy['v10_provenance'](memory,{'jobs':binding['post_disposition_jobs']})
 new_pool_provenance=legacy['v12_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})
 pool_provenance=legacy['v12_prior_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})
 preparation_provenance=legacy['v13_preparation_provenance'](memory,{'jobs':binding['post_disposition_jobs']})
 root=source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)
 require(utc(root['recorded_utc'])<=utc(binding['recorded_utc']),'binding predates source clearance')
 precommand_failure(memory,binding['post_disposition_jobs'],binding['recorded_utc'])
 base=memory.doc(plan['base_plan']);memory.map(base['source_pins'])
 # Replay explicit completed reads of the authenticated preimport/source inputs.
 # This is not constructor auto-population and does not copy Memory.files.
 for path,(pinned_sha,_) in tuple(memory.inputs.items()):snapshot.file(path,pinned_sha)
 base,_=legacy['v13_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)
 previous=legacy['predecessors'](snapshot,base)
 legacy['v9_validate_observed_input_closure'](snapshot,GATE_PATH,memory.pins)
 history={'schema':'persistent_string_promotion_post_disposition_history_v13','issuer':'root','recorded_utc':binding['recorded_utc'],
  'root_disposition':binding['auditor_bundle']['root_disposition'],'all_jobs_since_disposition_listed':True,
  'all_command_receipts_listed':True,'jobs':binding['post_disposition_jobs'],
  'all_known_control_pids':binding['all_known_control_pids'],**FALSE}
 history_ref=memory.add_history(history)
 inputs=h['Inputs'](snapshot,memory,memory.pins,checked['post']['strict_json']);inputs.all();h['source_reviews'](inputs)
 representation_provider=h['new_representation_provider'](inputs)
 representation_provider.assert_same_physical_map(memory.pins,memory.buffers)
 representation_provider.begin_phase('materializer.prepare')
 context=h['bundle_checks'](inputs,binding['auditor_bundle'],checked,legacy,previous,representation_provider=representation_provider)
 leaders,pids,last,sessions=h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'],representation_provider=representation_provider)
 bind_audit_outputs(binding,memory,history,checked,legacy,representation_provider);representation=archive_bytes(binding,memory)
 historical_representation=representation_provider.finish_phase()
 memory._representation_provider=representation_provider
 result={'schema':'persistent_string_promotion_v13_boundary_preparation_v1','history':history,'history_ref':history_ref,
  'complete_input_refs':dict(memory.pins),'leaders':leaders,'required_absent_pids':pids,
  'latest_history_utc':last.isoformat(),'post_disposition_sessions':sessions,'archive_representation':representation,
  'historical_representation':historical_representation,
  'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,**FALSE}
 memory._prepared_snapshot=snapshot
 memory._prepared_snapshot_identity=(snapshot,snapshot.files)
 memory._prepared_snapshot_observations=dict(snapshot.files)
 prepared_snapshot(memory)
 return seal_prepared_context(binding,buffers,(result,memory,checked,legacy,plan,base,previous))

def materialize(binding,buffers,issuance,*,prepared_context=None):
 """Produce exact gate bytes only from explicit root issuance and completed boundary records."""
 exact(issuance,'schema issuer issued_utc one_shot serial_slot_assigned fresh_root_absence independent_boundary_review proof_acceptance full_port_complete','root issuance')
 require(issuance['schema']=='persistent_string_promotion_v8_root_boundary_issuance_v1' and issuance['issuer']=='root'
         and issuance['one_shot']is True and issuance['serial_slot_assigned']is True,'separate explicit root one-shot issuance')
 false(issuance);utc(issuance['issued_utc'])
 if prepared_context is None:prepared_context=prepare(binding,buffers)
 else:prepared_context=reuse_prepared_context(binding,buffers,prepared_context)
 prepared,memory,checked,legacy,plan,base,previous=prepared_context
 representation_provider=memory._representation_provider
 representation_provider.assert_same_physical_map(memory.pins,memory.buffers)
 snapshot=prepared_snapshot(memory)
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
 legacy['v9_validate_observed_input_closure'](snapshot,GATE_PATH,gate['input_refs'])
 result=checked['recovery']['validate'](snapshot,memory,gate,gate_ref,plan,base,previous,legacy,checked,representation_provider=representation_provider)
 return {'schema':'persistent_string_promotion_v8_materialized_boundary_v1','gate':gate,'gate_ref':gate_ref,
  'history':prepared['history'],'history_ref':prepared['history_ref'],'checked_boundary':result,
  'guard_source':ref('guard'),'guard_arguments':[GATE_PATH,gate_ref['sha256']],
  'root_reviewed_exact_buffer_dispatch_still_required':True,
  'actual_guard_invoked':False,'physical_identity_or_current_absence_observed':False,
  'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}


def seal_prepared_context(binding, buffers, returned):
    require(type(returned) is tuple and len(returned) == 7, 'exact preparation tuple')
    result, memory, checked, legacy, plan, base, previous = returned
    require(type(memory) is Memory, 'exact prepared Memory type')
    require(not hasattr(memory, '_prepared_context'), 'preparation context cannot be resealed')
    require(type(binding) is dict and type(buffers) is dict, 'exact binding and supplied buffers')
    require(set(binding['input_refs']) == set(buffers), 'original supplied map keys')
    require(result['complete_input_refs'] == memory.pins, 'prepared physical map')
    for path, sha in binding['input_refs'].items():
        require(memory.pins.get(path) == sha and memory.buffers.get(path) is buffers[path],
                'prepared original byte object differs: ' + path)
    prepared_snapshot(memory)
    memory._prepared_context_byte_objects = tuple(sorted(memory.buffers.items()))
    memory._prepared_context_binding = binding
    memory._prepared_context_buffers = buffers
    memory._prepared_context_binding_digest = digest(encode(binding))
    memory._prepared_context_result_digest = digest(encode(result))
    memory._prepared_context = returned
    return returned

def reuse_prepared_context(binding, buffers, returned):
    require(type(returned) is tuple and len(returned) == 7, 'exact retained preparation tuple')
    result, memory, checked, legacy, plan, base, previous = returned
    require(type(memory) is Memory and getattr(memory, '_prepared_context', None) is returned,
            'only the original sealed preparation tuple may be reused')
    require(memory._prepared_context_binding is binding and memory._prepared_context_buffers is buffers,
            'retained preparation belongs to another binding or buffer map')
    require(digest(encode(binding)) == memory._prepared_context_binding_digest,
            'root binding changed after preparation')
    require(digest(encode(result)) == memory._prepared_context_result_digest,
            'preparation result changed after preparation')
    require(type(binding['input_refs']) is dict and set(binding['input_refs']) == set(buffers),
            'original supplied input set changed')
    require(result['complete_input_refs'] == memory.pins and set(memory.pins) == set(memory.buffers),
            'complete prepared physical map changed')
    require(set(memory.pins) == set(binding['input_refs']) | {result['history_ref']['path']},
            'only exact generated history may extend the original input map')
    for path, sha in binding['input_refs'].items():
        require(memory.pins.get(path) == sha and memory.buffers.get(path) is buffers[path],
                'retained original byte object changed: ' + path)
    anchors = memory._prepared_context_byte_objects
    require(type(anchors) is tuple and len(anchors) == len(memory.pins),
            'original byte-object anchor census changed')
    for path, raw in anchors:
        require(memory.buffers.get(path) is raw,
                'original sealed byte object changed: ' + path)
    history_ref = result['history_ref']
    require(memory.pins.get(history_ref['path']) == history_ref['sha256'] and
            digest(memory.buffers[history_ref['path']]) == history_ref['sha256'] and
            digest(encode(result['history'])) == history_ref['sha256'],
            'generated history changed after preparation')
    prepared_snapshot(memory)
    return returned
