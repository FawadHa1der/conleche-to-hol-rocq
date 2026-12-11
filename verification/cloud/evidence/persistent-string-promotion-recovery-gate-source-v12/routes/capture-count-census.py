"""Conservative metadata-only path union; no declared payload is opened or statted."""
import hashlib,json,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12/routes'
sources=[
 (E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json','231228151122baf6fb4792453233ea91e90af2917bc48cb0940e5fc95496cc6d','input_refs'),
 (C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c','checked_files'),
 (E/'pool-copy0-v6-timing-diagnostic-actual-v1/20261211T041115-cdeeb65229554cd7b25dcffd209623e2/receipt.json','7394d85f24acdefbed3025fa5fa153dfdbc6de8eed4b10989d7a7157b3a79834','inputs'),
 (E/'pool-copy0-v6-qed-factor-diagnostic-actual-v1/20261211T042526-8bf992fbc4804cb88c17560d2691b173/receipt.json','45971252036f7b16b0a9c9a66a34e4124339fce56f3d455bfc6011ae2cfbdd6f','inputs')]
union={};rows=[]
for p,h,field in sources:
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h;d=json.loads(b);pins=d[field]
 rows.append({'path':str(p),'sha256':h,'selected_field':field,'declared_count':len(pins)})
 for q,digest in {**pins,**({str(p):h}if field=='inputs'else{})}.items():union.setdefault(q,set()).add(digest)
stat_rows={};stat_bytes=0
for p in sorted(union):
 try:
  s=Path(p).lstat();kind='regular_file'if stat.S_ISREG(s.st_mode)else'symlink'if stat.S_ISLNK(s.st_mode)else'other'
  stat_rows[p]={'kind':kind,'stat_bytes':s.st_size}
  if kind=='regular_file':stat_bytes+=s.st_size
 except FileNotFoundError:stat_rows[p]={'kind':'missing'}
report={'schema':'persistent_string_promotion_v12_conservative_input_count_census_v1','sources':rows,
 'distinct_path_count':len(union),'declared_digest_variants':{p:sorted(v)for p,v in sorted(union.items())},
 'conflicting_path_count':sum(len(v)>1 for v in union.values()),'existing_helper_count_cap':8192,
 'existing_guard_count_cap':16384,'root_approved_successor_count_cap':16384,'count_increase_changes_no_byte_resource_lock_or_origin_limits':True,
 'final_v12_source_and_review_additions_included':False,'historical_source_path_migrations_applied':False,
 'declared_paths_stat_only':stat_rows,'stat_regular_file_byte_sum':stat_bytes,
 'payload_bytes_read_or_hashed':False,'physical_byte_feasibility_established':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(H/'conservative-input-count-census.json').open('xb')as f:f.write(b)
print(json.dumps({'path':str(H/'conservative-input-count-census.json'),'sha256':hashlib.sha256(b).hexdigest(),
 'distinct_paths':len(union),'conflicting_paths':report['conflicting_path_count'],'stat_regular_file_byte_sum':stat_bytes,
 'stat_kinds':{k:sum(r['kind']==k for r in stat_rows.values())for k in sorted({r['kind']for r in stat_rows.values()})},'payload_bytes_read_or_hashed':False}))
