"""Reconstruct the generated report from bounded metadata, never open the oversized report.

No selected payload reads, leaf census, preparation, process scan, proof or gate.
"""
import hashlib,json,stat
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
H=E/'persistent-string-promotion-boundary-selection-v7-draft';D=Path(__file__).parent
LIMIT=16*2**20;PART_LIMIT=8*2**20;checked={}
def encode(d):return (json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=LIMIT and p.resolve()==p
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));assert sha(b)==h;checked[str(p)]=h;return b
source=read(H/'assemble.py','edcc2d55b4da9f6410df5090c048c9517a3124e741c62964a4746dba52dc3616')
config=json.loads(read(H/'source-anchors.pending.json','8cd0313bf0173d2d27bc95fe6448d4e300d2b24389b468ca0f95edde291f30b9'))
binding=json.loads(read(H/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'))
manifest=json.loads(read(H/'manifest.json','0ba976ba4c6715b784a10bedc901ca42831dce34c6d59f1cb3f57fa6b89a0917'))
ns={'__name__':'bounded_generated_metadata_reconstruction','__file__':str(H/'assemble.py')}
exec(compile(source,str(H/'assemble.py'),'exec'),ns)
class StopBeforeCensus(Exception):pass
captured=[]
def stop(self):captured.append(self);raise StopBeforeCensus()
ns['Selection'].census=stop
try:ns['build'](config,True)
except StopBeforeCensus:pass
assert len(captured)==1;s=captured[0];assert s.pins==binding['input_refs']and len(s.pins)==7570
# These four metadata reads occur after the census in the frozen assembler.
# Replay only those reads and their pure source-review predicates. No census
# output is fabricated and no assembler publication function is reached.
for key in ('source_root','source_peer','materializer_root','materializer_peer'):
 a=config['successor_anchors'][key];review=s.doc(a['path'],a['sha256'],'final reviewed source clearance chronology');ns['clearance_review'](key,review,config['successor_anchors'],binding['recorded_utc'])
assert s.pins==binding['input_refs']and len(s.reads)==672
for p,row in s.reads.items():assert p not in checked or checked[p]==row['sha256'];checked[p]=row['sha256']
full={'pins':dict(sorted(s.pins.items())),'origins':s.origins,'historical_pair_redirects':s.redirects,'historical_lexical_alias_declarations':s.lexical_alias_declarations,'opaque_archive_inventories':s.opaque_inventories,'proof_acceptance':False,'full_port_complete':False}
encoded=encode(full);expected=manifest['checked_files'][str(H/'finite-metadata-closure.json')]
assert sha(encoded)==expected=='b3c19514932727a5ebf8c3ffd72d1a66a9877b74b4787a56ffb8c790028988ab'
assert len(encoded)==18841250
def save(name,data):
 b=encode(data);assert len(b)<=PART_LIMIT,(name,len(b));p=D/name;p.open('xb').write(b);return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
items=sorted(s.origins.items());chunks=[]
def split(items):
 data={'schema':'persistent_string_promotion_selection_v7_origin_part_v1','origins':dict(items),'proof_acceptance':False,'full_port_complete':False}
 if len(encode(data))>PART_LIMIT:
  assert len(items)>1;middle=len(items)//2;split(items[:middle]);split(items[middle:]);return
 chunks.append(data)
for i in range(0,len(items),512):split(items[i:i+512])
parts=[save('origins-part%03d.json'%(i+1),v)for i,v in enumerate(chunks)]
joined={}
for part in chunks:
 for p,origins in part['origins'].items():assert p not in joined;joined[p]=origins
assert joined==s.origins
index={'schema':'persistent_string_promotion_selection_v7_bounded_closure_projection_v1','binding':{'path':str(H/'boundary-bindings.draft.json'),'sha256':'e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'},'source':{'path':str(H/'assemble.py'),'sha256':checked[str(H/'assemble.py')]},'source_freeze_manifest':{'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]},'original_generated_report':{'path':str(H/'finite-metadata-closure.json'),'sha256':expected,'bytes':len(encoded)},'pins':dict(sorted(s.pins.items())),'historical_pair_redirects':s.redirects,'historical_lexical_alias_declarations':s.lexical_alias_declarations,'opaque_archive_inventories':s.opaque_inventories,'origin_parts':parts,'origin_entry_count':len(joined),'input_count':7570,'exact_original_pretty_encoding_sha256_reconstructed_from_bounded_metadata':expected,'oversized_original_report_opened_by_reconstruction':False,'original_current_file_bytes_rehashed_by_reconstruction':False,'source_census_intercepted_before_any_selected_leaf_stat':True,'four_final_source_review_reads_replayed':True,'actual_prepare_executed':False,'selected_payload_contents_read':False,'proof_acceptance':False,'full_port_complete':False}
iref=save('bounded-closure.json',index)
checked[str(Path(__file__))]=sha(Path(__file__).read_bytes())
validation=save('reconstruction-validation.json',{'schema':'persistent_string_promotion_selection_v7_bounded_reconstruction_validation_v1','index':iref,'checked_metadata_and_source_files':checked,'metadata_read_count':len(s.reads),'source_report_size':len(encoded),'source_report_reconstructed_sha256':expected,'origin_parts':len(parts),'largest_part_bytes':max(p['bytes']for p in parts),'metadata_read_limit_bytes':LIMIT,'output_part_limit_bytes':PART_LIMIT,'original_generated_report_was_not_opened':True,'original_current_report_file_hash_rechecked':False,'binding_and_selected_hashes_unchanged':True,'ordinary_proof_or_audit_job_added':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'bounded_index':iref,'validation':validation,'parts':len(parts),'largest_part_bytes':max(p['bytes']for p in parts),'original_report_reconstructed_sha256':expected,'oversized_report_opened':False,'input_count':7570,'full_port_complete':False},sort_keys=True))
