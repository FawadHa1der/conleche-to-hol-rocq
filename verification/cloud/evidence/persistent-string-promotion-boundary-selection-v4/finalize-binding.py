"""Finalize fixed canonical V9 metadata selection only; no payload hashing or prepare."""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v4'
OLD=E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json';OLD_SHA='da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655'
V4=E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py';V4_SHA='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5'
V4ROOT=C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json';V4ROOT_SHA='d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec'
V9ROOT=C/'persistent-string-promotion-recovery-root-source-review-v9.json';V9ROOT_SHA='4b4fbed3d5112f7c5b28fb9c6124b870a65fb4f5a8ce51a25eefea6c56f5cd37'
reads={}
def snap(p):
 s=p.lstat();assert p.is_absolute()and str(p)==str(p.resolve(strict=True))and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20
 for a in p.parents:
  q=a.lstat();assert stat.S_ISDIR(q.st_mode)and a.resolve(strict=True)==a
 return {k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def metadata(p,d):
 p=Path(p);s=snap(p);assert s['size']<=64*2**20;b=p.read_bytes();assert snap(p)==s and hashlib.sha256(b).hexdigest()==d
 reads[str(p)]={'sha256':d,'bytes':len(b)};return b

def doc(p,d):return json.loads(metadata(p,d))
def save(name,obj):
 p=H/name;b=(json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
old=doc(OLD,OLD_SHA);stage=doc(H/'retained-control-stage-v1.json','f690f58b83bfc7d8644eb23386abdf8b793e15ffb6ffa52a3744d123d0fa5de2');hold=doc(H/'unissued-v8-scan-hold-control.json','137a2a1309f95164b915d419938cca5196154e42c78bc74924c54fd25cf40c4d')
assert len(old)==17 and len(old['input_refs'])==2833 and len(old['post_disposition_jobs'])==2
source=metadata(V4,V4_SHA);tree=ast.parse(source);constants={}
def literal(node):
 if isinstance(node,ast.Constant):return node.value
 if isinstance(node,ast.Name):return constants[node.id]
 if isinstance(node,ast.BinOp)and isinstance(node.op,ast.Add):return literal(node.left)+literal(node.right)
 if isinstance(node,(ast.List,ast.Tuple)):return tuple(literal(x)for x in node.elts)
 if isinstance(node,ast.Dict):return {literal(k):literal(v)for k,v in zip(node.keys,node.values)}
 raise ValueError('unexpected fixed source constant syntax')
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in {'ROOT','CLOUD','E','OUTPUT','HISTORY_PATH','GATE_PATH','PYTHON','PYTHON_SHA','SOURCES'}:constants[n.targets[0].id]=literal(n.value)
sources=constants['SOURCES'];assert len(sources)==23 and constants['OUTPUT']==str(E/'persistent-string-promotion-boundary-bindings-v9')
assert constants['HISTORY_PATH']==str(E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json')
v9=doc(V9ROOT,V9ROOT_SHA);v4=doc(V4ROOT,V4ROOT_SHA)
for r in (v9,v4):assert r['source_review_passed']is True and r['blocking_findings']==[]and r['proof_acceptance']is False and r['full_port_complete']is False
assert len(v9['checked_files'])==101 and len(v4['checked_files'])==71
plan=doc(*sources['plan']);assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v9'and len(plan['source_inputs'])==17
peer=doc(*sources['source_peer']);assert peer['proof_acceptance']is False and peer['full_port_complete']is False
assert all(v9['checked_files'].get(p)==d for p,d in peer['checked_files'].items())
base=doc(plan['base_plan']['path'],plan['base_plan']['sha256'])
assert all(old['input_refs'].get(p)==d for p,d in base['source_pins'].items())
required={};origins={}
def add(p,d,label):
 assert type(p)is str and p.startswith('/')and str(Path(p))==p and '..'not in Path(p).parts and re.fullmatch('[0-9a-f]{64}',d)
 if p in required:assert required[p]==d,(p,'conflicting pins')
 required[p]=d;origins.setdefault(p,[]).append(label)
for p,d in stage['control_pins'].items():add(p,d,'previously_authorized_accepted77953_and_negative_controls')
add(hold['hold']['path'],hold['hold']['sha256'],'unissued_v8_scan_hold_record_only')
for name,(p,d)in sources.items():add(p,d,'frozen_V4_SOURCES:'+name)
add(str(V4),V4_SHA,'cleared_materializer_V4_source');add(str(V4ROOT),V4ROOT_SHA,'materializer_V4_root_clearance');add(str(V9ROOT),V9ROOT_SHA,'V9_dispatch_root_clearance')
for label,mp in [('V9_root_101',v9['checked_files']),('V4_root_71',v4['checked_files']),('V9_plan_source_inputs_17',plan['source_inputs'])]:
 for p,d in mp.items():add(p,d,label)
# The unchanged old source/control maps were accepted by77953 and all original pins remain intact.
# No recursive traversal of arbitrary nested operational maps or payload labels occurs.
pins=dict(old['input_refs']);added={}
for p,d in required.items():
 if p in pins:assert pins[p]==d,(p,'original pin changed')
 else:pins[p]=d;added[p]=d
assert len(pins)<=8192
assert constants['PYTHON']in pins and pins[constants['PYTHON']]==constants['PYTHON_SHA']
alias=constants['PYTHON'].removesuffix('3.12')+'3';assert alias not in pins
assert constants['HISTORY_PATH']not in pins and constants['GATE_PATH']not in pins and str(H/'boundary-bindings.draft.json')not in pins
# Global stat census before any newly selected source/control byte hashes; never open old payloads.
rows={p:snap(Path(p))for p in sorted(pins)};total=sum(r['size']for r in rows.values());assert total<=2*2**30
for p,d in required.items():
 assert Path(p).suffix in {'.json','.jsonl','.py','.md','.txt','.diff','.stdout','.stderr'},p
 metadata(p,d)
assert all(snap(Path(p))==s for p,s in rows.items())
now=datetime.datetime.now(datetime.timezone.utc);assert now>=max(datetime.datetime.fromisoformat(r['recorded_utc'])for r in (v9,v4))
new=copy.deepcopy(old);new['recorded_utc']=now.isoformat();new['input_refs']=dict(sorted(pins.items()))
assert len(new)==17 and all(new[k]==old[k]for k in old if k not in ('recorded_utc','input_refs'))
binding=save('boundary-bindings.draft.json',new)
coverage=save('source-control-closure.json',{'schema':'persistent_string_promotion_v9_source_control_selection_closure_v1','materializer':{'path':str(V4),'sha256':V4_SHA},'materializer_root':{'path':str(V4ROOT),'sha256':V4ROOT_SHA},'dispatch_root':{'path':str(V9ROOT),'sha256':V9ROOT_SHA},'source_descriptors':{k:{'path':p,'sha256':d}for k,(p,d)in sources.items()},'V9_root_map_count':101,'V4_root_map_count':71,'V9_source_input_count':17,'V9_peer_checked_map_covered_by_root':True,'base_V6_source_pins_all_preserved':True,'required_pins':dict(sorted(required.items())),'origins':dict(sorted(origins.items())),'collector_V3_controls_added_only_if_declared':True,'new_output_generation':constants['OUTPUT'],'existing_protocol_tags_retained':True,'no_payload_read':True,'no_actual_prepare':True,'proof_acceptance':False,'full_port_complete':False})
statref=save('leaf-size-metadata-final.json',{'schema':'persistent_string_promotion_v9_final_binding_stat_census_v1','recorded_utc':now.isoformat(),'input_count':len(pins),'total_stat_bytes':total,'count_cap':8192,'leaf_cap':256*2**20,'total_cap':2*2**30,'remaining_margin':2*2**30-total,'at_or_above_leaf_cap':[p for p,s in rows.items()if s['size']>=256*2**20],'leaves':rows,'payload_read':False,'actual_physical_input_hashes_observed':False,'proof_acceptance':False,'full_port_complete':False})
readref=save('verified-final-metadata-reads.json',{'schema':'persistent_string_promotion_v9_final_metadata_reads_v1','files':dict(sorted(reads.items())),'metadata_limit':64*2**20,'no_payload_read':True,'proof_acceptance':False,'full_port_complete':False})
capsule=save('capsule-draft.json',{'schema':'persistent_string_promotion_v9_final_finite_binding_draft_v1','binding':binding,'original_binding':{'path':str(OLD),'sha256':OLD_SHA},'recorded_utc':now.isoformat(),'input_count':len(pins),'total_stat_bytes':total,'old_input_count':2833,'old_total_stat_bytes':1330047874,'added_count':len(added),'added_bytes':sum(rows[p]['size']for p in added),'added_pins':dict(sorted(added.items())),'changed_binding_fields':['recorded_utc','input_refs'],'binding_field_count':17,'canonical_alias_key_absent':True,'all_old_pins_and_vectors_preserved':True,'history_jobs_unchanged_count':2,'no_capture_or_source_review_fabricated_as_job':True,'future_history_path':constants['HISTORY_PATH'],'future_gate_path':constants['GATE_PATH'],'old_v8_history_and_result_retained':True,'source_control_closure':coverage,'stat_census':statref,'metadata_reads':readref,'timestamp_after_both_root_clearances':True,'caps_unchanged':True,'actual_prepare_accepted':False,'no_payload_read':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'binding':binding,'capsule':capsule,'source_closure':coverage,'stat_census':statref,'input_count':len(pins),'total_stat_bytes':total,'added_count':len(added),'new_source_control_count':len(required),'no_payload_read':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
