"""Freeze the finite selection metadata/source packet without payload reads."""
import hashlib,json,stat
from pathlib import Path
H=Path(__file__).parent
def raw(p):
 s=p.lstat();assert p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));return b
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(raw(p)).hexdigest(),'bytes':p.stat().st_size}
def doc(p):return json.loads(raw(p))
def save(name,d):
 p=H/name;p.open('x').write(json.dumps(d,indent=2,sort_keys=True)+'\n');return ref(p)
binding=doc(H/'boundary-bindings.draft.json');summary=doc(H/'selection-summary.json');census=doc(H/'leaf-size-metadata-final.json');reads=doc(H/'verified-metadata-reads.json');closure=doc(H/'finite-metadata-closure.json');history=doc(H/'history-selection.json')
assert ref(H/'boundary-bindings.draft.json')['sha256']=='e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'
assert len(binding)==17 and len(binding['input_refs'])==7570 and binding['input_refs']==closure['pins']
assert set(census['leaves'])==set(binding['input_refs'])and sum(v['size']for v in census['leaves'].values())==summary['known_input_stat_bytes']==1638318523
assert summary['pending_successor_anchors']==[] and summary['extended_descriptors_without_selected_leaf_count']==0
assert history['jobs']==binding['post_disposition_jobs']and len(history['leaders'])==467 and history['control_pids']==binding['all_known_control_pids']and len(history['control_pids'])==42
assert history['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]
assert len(reads['files'])==672
for p,row in reads['files'].items():assert hashlib.sha256(raw(Path(p))).hexdigest()==row['sha256']
for p,h in history['checked_metadata_files'].items():assert hashlib.sha256(raw(Path(p))).hexdigest()==h
for d in (binding,summary,census,reads,closure,history):assert d['proof_acceptance']is False and d['full_port_complete']is False
paths=sorted(p for p in H.iterdir()if p.is_file());assert all(p.name not in ('manifest.json','selection-freeze.json','freeze-tool-collection.json')for p in paths)
pins={str(p):ref(p)['sha256']for p in paths}
mref=save('manifest.json',{'schema':'persistent_string_promotion_v7_selection_source_metadata_manifest_v1','checked_files':pins,'file_count':len(pins),'actual_metadata_inputs':{p:v['sha256']for p,v in reads['files'].items()},'selected_payload_maps_dereferenced':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False})
fref=save('selection-freeze.json',{'schema':'persistent_string_promotion_v7_metadata_selection_freeze_v1','manifest':mref,'binding':ref(H/'boundary-bindings.draft.json'),'source':ref(H/'assemble.py'),'configuration':ref(H/'source-anchors.pending.json'),'history_selection':ref(H/'history-selection.json'),'stat_census':ref(H/'leaf-size-metadata-final.json'),'tool_collection':ref(H/'selection-tool-collection.json'),'input_count':7570,'total_stat_bytes':1638318523,'baseline_entries_conserved_under_exact_historical_projection':4406,'ordinary_jobs':7,'ordinary_leaders':467,'ordinary_controls':42,'pending_successor_anchor_count':0,'actual_prepare_executed':False,'current_payload_hashes_verified':False,'independent_and_root_metadata_reviews_pending':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':mref,'freeze':fref,'file_count':len(pins),'binding':ref(H/'boundary-bindings.draft.json'),'input_count':7570,'total_stat_bytes':1638318523,'full_port_complete':False},sort_keys=True))
