"""Finite checkpoint of reviewed V13, finalized MAT8 and pure summary sources."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';D=Path(__file__).parent
checked={};sizes={}
EXTERNAL_SOURCES={'/workspace/.proof-native/linux-generated/AguaCheckerSourceData.v':'1a277005e04ca398437fa3caada056f75e3ec4e7b28ba939df5af27481c4b335','/workspace/.proof-native/linux-generated/AguaCheckerSourcePart040.v':'718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d','/workspace/.proof-native/linux-generated/AguaCheckerSourcePart041.v':'9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044'}
def read(p,h=None):
 p=Path(p);assert (p.is_relative_to(R)or EXTERNAL_SOURCES.get(str(p))==h and h is not None) and not p.is_symlink()
 b=p.read_bytes();assert len(b)<32*2**20
 actual=hashlib.sha256(b).hexdigest();assert h is None or h==actual,(str(p),h,actual)
 assert str(p)not in checked or checked[str(p)]==actual
 checked[str(p)]=actual;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
seeds=[
(C/'persistent-string-promotion-recovery-root-source-review-v13.json','19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c','checked_files'),
(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188','checked_files'),
(C/'persistent-string-promotion-historical-representation-summary-root-source-review-v1.json','f7fb73d7aaa96a0d03bf0e573c30d61a9351056920b987908644799b2be15fa3','checked_files'),
(H/'combined-source-independent-v1/manifest.json','7a14f447113326f7857f77d23e56f8b39a35aab0a04197e8ef70bba11d23cd09','files'),
(H/'combined-source-independent-v1/freeze.json','54ecc050f85300b8cd45dcc0ffec8a65f7641e1996ec30a764aceab917af3c17',None),
(E/'persistent-string-promotion-boundary-builder-independent-source-v8/manifest.json','91d34f64aafe0cba03ea8ce225ea1ae128ad8224f963c7d60a0ca6b26f32abdc','files'),
(E/'persistent-string-promotion-boundary-builder-independent-source-v8/freeze.json','70d32dcd1d69b40d4438990b34b406ce8452d0dcc05aca985d81a29a46050693',None)]
for p,h,key in seeds:
 d=doc(p,h);assert d['proof_acceptance']is d['full_port_complete']is False
 if key:
  for q,digest in d[key].items():read(q,digest)
extras=[
(H/'combined-source-independent-seal-tool-return-v1.json','077a2b04a7aca8d519b017a9ec07a99302bafd78dd2f7bd1544c83e6ddb12ee3'),
(E/'persistent-string-promotion-boundary-builder-independent-source-v8-seal-tool-return.json','0239a01aae7ecd70827cf7120c7b7c26eaef88d8491ba929a61e029504d5575a'),
(E/'persistent-string-promotion-v13-known-source-census-v1/census.json','c19f776e2ccb72e11a91efd6a524d060370fc9d495904989d0d07810d5c3d279')]
for p,h in extras:read(p,h)
for rel in [
'persistent-string-promotion-recovery-root-review-source-v13/tool-return.json',
'persistent-string-promotion-boundary-builder-root-source-v8/tool-return.json',
'persistent-string-promotion-historical-representation-summary-root-v1/tool-return.json',
'persistent-string-promotion-historical-representation-summary-source-v1/freeze-tool-return.json',
'persistent-string-promotion-historical-representation-summary-independent-v1/freeze-tool-return.json',
'persistent-string-promotion-boundary-builder-source-v8/materializer-context.json',
'persistent-string-promotion-boundary-builder-source-v8/finalization-tool-return.json']:
 read(E/rel)
for rel in ('freeze-tool-return.json','mat-context-binding-tool-return.json'):read(H/rel)
read(D/'seal.py');read(D/'attempt01-tool-return.json');read(Path(__file__))
def put(p,obj):
 b=(json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
inventory=put(D/'inventory.json',{'schema':'promotion_v13_combined_source_checkpoint_inventory_v1','files':checked,'file_count':len(checked),'bytes':sum(sizes.values()),'external_generated_source_dependencies':EXTERNAL_SOURCES,'runtime_closure_authority':False,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'promotion_v13_combined_source_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,'checked_files':checked,'combined_source_root':{'path':str(seeds[0][0]),'sha256':seeds[0][1]},'materializer_source_root':{'path':str(seeds[1][0]),'sha256':seeds[1][1]},'summary_source_root':{'path':str(seeds[2][0]),'sha256':seeds[2][1]},'final_materializer_sha256':'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71','source_components_cleared':True,'materializer_finalization_only_two_review_hashes_changed':True,'current_source_modules_physically_hashed_by_combined_root':694,'final_materializer_independent_checks':64,'summary_independent_checks':246,'all_final_runtime_inputs_counted':False,'downstream_source_integration_cleared':False,'complete_final_phase_budget_proved':False,'actual_prepare_or_proof_run_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
review=put(C/'persistent-string-promotion-v13-combined-source-root-checkpoint-v1.json',record)
allow=sorted({p for p in checked if Path(p).is_relative_to(R)}|{inventory['path'],review['path']})
with(D/'commit-allowlist.txt').open('x')as f:f.write(''.join(str(Path(p).relative_to(R))+'\n'for p in allow))
print(json.dumps({'checkpoint':review,'inventory':inventory,'checked_files':len(checked),'checked_bytes':sum(sizes.values()),'full_port_complete':False},sort_keys=True))
