"""Finite static history/provider-map demand audit; no consumer or payload reads."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};required={};reasons={};groups={};redirects={};logical={}
def raw(p,h):
 p=Path(p);assert p.is_relative_to(C)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.name.endswith('.json'))
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h;checked[str(p)]=h;return b
def descriptor(d):
 assert type(d)is dict and 'path'in d and 'sha256'in d;return {k:d[k]for k in ['path','sha256']}
def doc(d):
 d=descriptor(d);assert d['path'].endswith('.json');return json.loads(raw(d['path'],d['sha256']))
def constants(source):
 out={}
 def ev(n):
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,ast.Name):return out[n.id]
  if isinstance(n,ast.UnaryOp)and isinstance(n.op,ast.USub):return -ev(n.operand)
  if isinstance(n,ast.BinOp):
   a,b=ev(n.left),ev(n.right)
   if isinstance(n.op,ast.Add):return a+b
   if isinstance(n.op,ast.Div):return str(Path(a)/b)
  if isinstance(n,ast.Dict):return {ev(k):ev(v)for k,v in zip(n.keys,n.values)}
  if isinstance(n,(ast.List,ast.Tuple)):return [ev(v)for v in n.elts]
  if isinstance(n,ast.Subscript):return ev(n.value)[ev(n.slice)]
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ['str','Path']and len(n.args)==1:return str(ev(n.args[0]))
  raise ValueError('not a supported literal expression')
 for n in ast.parse(source).body:
  if isinstance(n,ast.Assign):
   for target in n.targets:
    if isinstance(target,ast.Name):
     try:out[target.id]=ev(n.value)
     except (ValueError,KeyError,TypeError,AttributeError):pass
 return out
source_path=E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py';source=raw(source_path,'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588');env=constants(source)
binding_ref={'path':str(D/'boundary-bindings.draft.json'),'sha256':'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'};binding=doc(binding_ref);pins=binding['input_refs']
policy=doc({'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'),'sha256':'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'})
replacement={(str(R/'rocq/AguaLArenaPoolCopy0Loop.v'),'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')}
for ver in ['V11_POOL','V12_POOL','V13_PREPARATION']:replacement[(env[ver+'_CHECKED_SOURCE'],env[ver+'_CHECKED_OLD'])]=env[ver+'_CHECKED_BEFORE']
def add(d,why,historical=False):
 d=descriptor(d);p,h=d['path'],d['sha256'];q=replacement.get((p,h),p)if historical else p
 if p!=q:redirects[p+'@'+h]={'logical_path':p,'physical_path':q,'sha256':h}
 assert q not in required or required[q]==h,(q,h,required.get(q));required[q]=h;reasons.setdefault(q,[])
 if why not in reasons[q]:reasons[q].append(why)
def metadata(d,why):add(d,why);return doc(d)
def merge(m,why,historical=True):
 assert type(m)is dict
 for p,h in m.items():add({'path':p,'sha256':h},why,historical)
# Exact seven policy-selected G7 map authorities. Only the selected members are
# logical; nonselected paths route through the explicit four historical redirects.
before=set(required)
for tag,scope in policy['G7']['map_contexts'].items():
 assert repr(tag)in source.decode();j=metadata(scope['source_record'],'G7 scope '+tag+' source_record');m=j[scope['source_field']]
 assert len(m)==scope['logical_map_entry_count']and hashlib.sha256(json.dumps(m,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()==scope['logical_map_canonical_sha256']
 represented=set(scope['selected_paths']);assert represented<=m.keys()
 for p in represented:assert m[p]==policy['G7']['selected_logical_obligations'][p]['sha256']
 merge({p:h for p,h in m.items()if p not in represented},'G7 scope '+tag+' physical remainder')
 logical[tag]={'represented_count':len(represented),'complete_map_count':len(m),'physical_remainder_count':len(m)-len(represented),'source_record':scope['source_record'],'source_field':scope['source_field']}
groups['seven_G7_scoped_physical_remainders']=len(set(required)-before)
# v12_direct_diagnostic calls both fixed branches because both jobs are present.
before=set(required)
for sid in [42707,46293]:
 spec=env['V12_DIRECT_SPECS'][sid];assert next(j for j in binding['post_disposition_jobs']if j['session_id']==sid)==spec['job']
 loaded={k:metadata(spec[k],str(sid)+' direct '+k)for k in ['collection','receipt','request','ancestry','copy_manifest','source_root','proposal']}
 add(spec['runner_source'],str(sid)+' direct runner_source')
 root=loaded['source_root'];receipt=loaded['receipt']
 merge(root['checked_files'],str(sid)+' source_root.checked_files');merge(receipt['inputs'],str(sid)+' receipt.inputs')
 if sid==42707:
  copy_root=metadata(spec['copy_root'],'42707 copy_root');metadata(spec['copy_parameters'],'42707 copy_parameters');add(root['copy_helper'],'42707 root.copy_helper')
  merge(copy_root['checked_files'],'42707 copy_root.checked_files')
  actual=metadata(env['V12_TIMING_ROOT_ACTUAL'],'42707 raw closure root_actual');merge(actual['checked_files'],'42707 root_actual.checked_files')
  for name,h in env['V12_TIMING_RAW_EVIDENCE'].items():add({'path':spec['attempt']+'/'+name,'sha256':h},'42707 exact raw evidence')
 else:
  metadata(spec['previous_copy_manifest'],'46293 previous_copy_manifest')
  for ref,name in [(root['peer'],'source_peer'),(spec['root_actual'],'root_actual'),(spec['peer_actual'],'peer_actual')]:
   review=metadata(ref,'46293 '+name);merge(review['checked_files'],'46293 '+name+'.checked_files')
groups['two_direct_diagnostic_routes_additional']=len(set(required)-before)
# Direct failed-generation control metadata accesses. Raw evidence maps for G7
# were covered via the exact represented scopes above; retained receipt copies
# are independently demanded metadata by v13_failed_job_controls.
before=set(required)
for ver,sid in [('V11',73700),('V12',70628),('V13',48634)]:
 assert any(j['session_id']==sid for j in binding['post_disposition_jobs'])
 hist=metadata(env[ver+'_FAILED_CONTROL_HISTORY'],ver+' failed control history')
 metadata(hist['prior_preflight'],ver+' failure prior_preflight');metadata(env[ver+'_FAILURE_METADATA'],ver+' failure metadata')
 if ver=='V13':
  evidence=metadata(env['V13_FAILED_RECEIPT_METADATA'],'V13 failed receipt metadata')
  for row in evidence['rows']:add(row['retained_receipt'],'V13 retained receipt exact copy')
for key in ['V13_PREFIX_HISTORY','V13_PREFIX_VECTORS','V13_PREFIX_STATUS','V12_PREFIX_HISTORY']:add(env[key],'v13_history_scope '+key)
groups['failed_controls_and_prefix_additional']=len(set(required)-before)
excluded=[]
for whole in policy['whole_representations'].values()if type(policy['whole_representations'])is dict else policy['whole_representations']:
 if type(whole)is dict and 'path'in whole:excluded.append(whole['path'])
# Explicit limits: this finite scan must not imply evaluation of delegated code.
unresolved=['Original legacy predecessors, verify_recipe and observed-input-closure internals beyond the prior2989 report.','V10/V11/V12 non-diagnostic collected-pair/template/receipt adapters beyond the direct failure-control metadata enumerated here.','G7 expected-input union semantic reconstruction and every dynamic raw reader inside receipt/template functions beyond its exact policy map authorities.','HOL fixed_post_replay and guard.validate_recovery delegated whole-map readers; provider must enforce their declared whole contexts at runtime.','MAT preserved_archive_job and portable_decoder_job internals handled by a separate child report; not asserted here.','Remaining delegated provenance validation predicates are not executed by this scan. A runtime preparation can still fail closed.']
missing={p:h for p,h in required.items()if p not in pins};conflicts={p:{'required':h,'selected':pins[p]}for p,h in required.items()if p in pins and pins[p]!=h}
self_raw=Path(__file__).read_bytes();checked[str(Path(__file__))]=hashlib.sha256(self_raw).hexdigest()
report={'schema':'promotion_v13_prepare_history_physical_demand_static_audit_v1','binding':binding_ref,'checked_source_metadata':dict(sorted(checked.items())),'required_physical_refs':dict(sorted(required.items())),'required_physical_ref_count':len(required),'selected_exact_count':sum(pins.get(p)==h for p,h in required.items()),'missing':missing,'conflicts':conflicts,'physical_ref_reasons':reasons,'groups_additional_distinct':groups,'logical_G7_scope_counts':logical,'explicit_historical_redirects':list(redirects.values()),'scope':'Seven exact G7 policy map physical remainders, two exact direct diagnostics, failed control/prefix metadata. No generic recursive descriptor expansion.','unresolved_delegated_calls':unresolved,'whole_HOL_archives_not_added_as_physical_by_this_scan':True,'source_AST_only_no_runtime_definition_calls':True,'selected_nonmetadata_payloads_read_or_statted':False,'provider_prepare_or_consumer_executed':False,'failed_selection_modified':False,'exhaustive_prepare_closure_proved':False,'new_runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'history-physical-audit.json';b=(json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'required_physical_refs':len(required),'metadata_files':len(checked),'missing':missing,'conflicts':conflicts,'full_port_complete':False},sort_keys=True))
