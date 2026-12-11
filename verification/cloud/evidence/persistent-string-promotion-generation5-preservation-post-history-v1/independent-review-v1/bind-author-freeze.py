"""Bind completed author packet without changing sealed independent review."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent;A=H.parent/'attempt02';checked={}
def read(p,h=None):
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
m=doc(A/'manifest.json','2e251455c323925fc4514dbf4c631595852d66222bcd03eea757aaa16e33b594')
f=doc(A/'freeze.json','eb093141b87c03b4421930f8ab27b1934851a4bc66a298bca120a91821abd4d0')
assert m['file_count']==len(m['checked_files'])==43 and m['metadata_check_count']==79
for p,h in m['checked_files'].items():
 p=Path(p);assert p.is_relative_to(H.parent);read(p,h)
assert all(m[k]is False for k in ('archive_payload_read','ordinary_job_added_for_metadata','payload_input_maps_dereferenced','proof_acceptance','full_port_complete'))
read(A/'freeze-tool-collection.json')
peer=doc(H/'freeze.json','96b2196d1954224407477bc79ea993ca8a004364c6b66c6acae3a687ed4a48b8')
pm=doc(H/'manifest.json','f496415f8ff636f4088c522f4c5b65247fe04fd359d239c79a7e1b89e6527dab')
assert peer['manifest']['sha256']==checked[str(H/'manifest.json')]
for p,h in pm['checked_files'].items():read(Path(p),h)
read(H/'seal-tool-return.json');read(Path(__file__))
record={'schema':'generation5_post_history_independent_final_author_freeze_binding_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'author_manifest':{'path':str(A/'manifest.json'),'sha256':checked[str(A/'manifest.json')]},'author_freeze':{'path':str(A/'freeze.json'),'sha256':checked[str(A/'freeze.json')]},'independent_freeze':{'path':str(H/'freeze.json'),'sha256':checked[str(H/'freeze.json')]},'all43_author_files_rehashed':True,'source_and_retained_metadata_only':True,'independent39_checks_already_passed_not_rerun':True,'checked_files':checked,'review_passed':True,'blocking_findings':[],'archive_payload_read':False,'runtime_input_map_rehashed':False,'fresh_process_scan':False,'future_admission_anchor_finalized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'final-author-freeze-binding.json';b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'binding':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
