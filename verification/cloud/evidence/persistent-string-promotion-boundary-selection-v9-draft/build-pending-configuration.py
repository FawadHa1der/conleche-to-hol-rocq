"""Bounded metadata seed inventory for pending V9 selection; no final binding."""
import hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
MAX=16*2**20
checked={}
def need(v,m):
 if not v:raise ValueError(m)
def raw(p):
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=MAX and p.resolve()==p,'bounded metadata/source '+str(p));b=p.read_bytes();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==tuple(getattr(p.lstat(),k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns')),'stable metadata');checked[str(p)]=hashlib.sha256(b).hexdigest();return b
def ref(p):raw(p);return {'path':str(p),'sha256':checked[str(p)]}
def save(n,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();need(len(b)<=MAX,'bounded source output');p=D/n
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
source=D/'assemble-v2.py';ns={'__name__':'_source_inventory_only','__file__':str(source)};exec(compile(raw(source),str(source),'exec'),ns)
map_sources=[{'descriptor':ref(E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json'),'field':'input_refs'}]
root_names=[
'persistent-string-promotion-v6-failure-root-metadata-disposition-v1.json',
'persistent-string-promotion-generation6-failure-independent-review-v1.json',
'persistent-string-promotion-generation6-preservation-root-source-review-v1.json',
'persistent-string-promotion-generation6-preservation-independent-source-review-v1.json',
'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json',
'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json',
'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json',
'pool-copy0-v6-timing-diagnostic-root-source-review-v1.json',
'pool-copy0-v6-timing-diagnostic-independent-source-review-v1.json',
'pool-copy0-v6-timing-root-actual-review-v1.json',
'pool-copy0-v6-qed-factor-independent-source-review-v1.json',
'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json',
'pool-copy0-v6-qed-factor-root-actual-review-v1.json',
'pool-copy0-v6-qed-factor-independent-actual-review-v1.json',
'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json']
packet={}
for n in root_names:
 p=C/n;r=ref(p);v=json.loads(raw(p));packet[r['path']]=r['sha256']
 if type(v.get('checked_files'))is dict:map_sources.append({'descriptor':r,'field':'checked_files'})
for dirname,receipt in [('pool-copy0-v6-timing-diagnostic-actual-v1','20261211T041115-cdeeb65229554cd7b25dcffd209623e2'),('pool-copy0-v6-qed-factor-diagnostic-actual-v1','20261211T042526-8bf992fbc4804cb88c17560d2691b173')]:
 p=E/dirname/receipt/'receipt.json';map_sources.append({'descriptor':ref(p),'field':'inputs'})
 # Actual evidence is retained by its exact receipt fields; never open declared
 # proof inputs or produced binary objects during this metadata inventory.
 v=json.loads(raw(p))
 if type(v.get('outputs'))is dict:map_sources.append({'descriptor':ref(p),'field':'outputs'})
# Enumerate only completed source/control packets, not diagnostic/native payloads.
packet_roots=[p for p in sorted(E.iterdir())if p.is_dir()and(p.name.startswith('persistent-string-promotion-generation6-')or p.name.startswith('pool-copy0-v6-'))and not any(x in p.name for x in ('diagnostic-actual','diagnostic-copy','diagnostic-work'))]
packet_roots.extend([E/'persistent-string-promotion-v6-failure-root-metadata-v1',E/'persistent-string-promotion-launch-source-v7',E/'persistent-string-promotion-gate-materialization-root-launch-v6',E/'persistent-string-promotion-actual-launch-v6'])
omitted=[]
for root in packet_roots:
 for p in sorted(root.rglob('*')):
  if not p.is_file()or p.suffix not in ('.json','.py','.md','.txt','.diff','.sh'):continue
  # A completed runtime record may mention huge payload inventories; no file
  # above the unchanged metadata read bound is opened.
  if p.lstat().st_size>MAX:omitted.append({'path':str(p),'size':p.lstat().st_size,'reason':'exceeds16MiBmetadatareadbound'});continue
  rr=ref(p);packet[rr['path']]=rr['sha256']
need(not omitted,'explicit oversized packet metadata requires bounded representation')
for key in ('BASE','OLD_HISTORY','PREFIX','VECTORS','PREFIX_PEER','PROMOTION'):
 rr=ns[key];need(ref(Path(rr['path']))==rr,'fixed source descriptor');packet[rr['path']]=rr['sha256']
config={'schema':'persistent_string_promotion_selection_v9_configuration_v1','map_sources':map_sources,'packet_metadata':[{'path':p,'sha256':h}for p,h in sorted(packet.items())],
 'source_plan':None,'v12_root_review':None,'v12_peer_review':None,'materializer':None,'materializer_root_review':None,'materializer_peer_review':None,
 'history_completeness_basis':'root must independently establish no later ordinary jobs before admission'}
# Preliminary union only. Exact final V12 source/reviews are intentionally absent.
base=json.loads(raw(Path(ns['BASE']['path'])));promo=json.loads(raw(Path(ns['PROMOTION']['path'])));peer=json.loads(raw(Path(ns['PREFIX_PEER']['path'])))
declarations=[('base',base['input_refs']),('promotion',promo['checked_files']),('prefix_peer',peer['checked_files'])]
for item in map_sources:declarations.append((item['descriptor']['path']+'#'+item['field'],json.loads(raw(Path(item['descriptor']['path'])))[item['field']]))
declarations.append(('explicit completed source/control metadata',packet));pins,projection=ns['merge'](declarations);rows,total=ns['census'](pins)
cref=save('configuration.pending.json',config)
census=save('preliminary-census.json',{'schema':'persistent_string_promotion_selection_v9_preliminary_metadata_census_v1','configuration':cref,'map_source_count':len(map_sources),'packet_metadata_count':len(packet),'input_count':len(pins),'total_input_bytes_stat_only':total,'projected_pairs':projection,'metadata_checked_files':checked,'stat_only_rows':rows,'v12_final_source_and_reviews_included':False,'final_binding_issued':False,'selected_payload_contents_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'configuration':cref,'preliminary_census':census,'map_sources':len(map_sources),'packet_metadata':len(packet),'input_count':len(pins),'total_input_bytes_stat_only':total,'remaining_stat_byte_capacity':2*2**30-total,'remaining_count_capacity':16384-len(pins),'final_v12_additions_pending':True,'payload_reads':False},sort_keys=True))
