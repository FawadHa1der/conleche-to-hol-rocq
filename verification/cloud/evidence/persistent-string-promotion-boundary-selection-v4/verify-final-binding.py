"""Independent equation/delta checks for final metadata-only selection; no validators or payloads."""
import hashlib,json,datetime
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');C=E.parent;H=E/'persistent-string-promotion-boundary-selection-v4'
def doc(p,d):
 assert p.stat().st_size<=64*2**20;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return json.loads(b)
old=doc(E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json','da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655')
new=doc(H/'boundary-bindings.draft.json','f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')
closure=doc(H/'source-control-closure.json','89f38c9c57930351c953a88cf02d4579af174f31aef27c8fa6591d17955a43e6')
census=doc(H/'leaf-size-metadata-final.json','0b006580c6fcf9225fe8e23d12d90e4f53aed0c4085728dc6985d6abe2866cf5')
checks=[]
def check(name,v):assert v,name;checks.append(name)
check('exact existing17-field schema retained',set(old)==set(new)and len(new)==17 and new['schema']=='persistent_string_promotion_v8_boundary_bindings_v1')
check('only input_refs and recorded_utc changed',all(old[k]==new[k]for k in old if k not in ('input_refs','recorded_utc')))
check('all original2833 pins unchanged',len(old['input_refs'])==2833 and all(new['input_refs'][p]==d for p,d in old['input_refs'].items()))
check('new map is exact union of original and declared authorized requirements',new['input_refs']=={**old['input_refs'],**closure['required_pins']})
check('all23 fixed V4 source descriptors selected',len(closure['source_descriptors'])==23 and all(new['input_refs'][v['path']]==v['sha256']for v in closure['source_descriptors'].values()))
for label,path,digest,count in [('V9 root',C/'persistent-string-promotion-recovery-root-source-review-v9.json','4b4fbed3d5112f7c5b28fb9c6124b870a65fb4f5a8ce51a25eefea6c56f5cd37',101),('V4 root',C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json','d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec',71)]:
 root=doc(path,digest)
 check(label+' complete checked map included',len(root['checked_files'])==count and all(new['input_refs'].get(p)==d for p,d in root['checked_files'].items())and new['input_refs'][str(path)]==digest)
 check(label+' clearance predates new binding',datetime.datetime.fromisoformat(root['recorded_utc'])<=datetime.datetime.fromisoformat(new['recorded_utc']))
check('exact two old jobs and original control vector preserved',len(new['post_disposition_jobs'])==2 and new['post_disposition_jobs']==old['post_disposition_jobs']and new['all_known_control_pids']==old['all_known_control_pids'])
check('no lexical Python alias admitted','/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'not in new['input_refs'])
check('canonical interpreter retained',new['input_refs']['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12']=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
check('fixed194-byte implicit native log preserved',new['input_refs']['/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log']=='4282e5a9a14bae16a149c4e009dbcca104eb6570e368908a25d7a920be683cec'and census['leaves']['/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log']['size']==194)
for name,d in [('post-disposition-history.json','3ea061014c3b19143e53bb792fd635979e5e1c9daed3c42f3029b6fe9048f83f'),('preparation-result.json','d8984609fbfc85f2ddb213c3fadb826e3616449b9c9130df7503187729bc5b2f')]:
 check('accepted V8 '+name+' retained',new['input_refs'][str(E/'persistent-string-promotion-boundary-bindings-v8'/name)]==d)
check('futureV9 history gate result and binding are not self-inputs',all(str(p)not in new['input_refs']for p in [H/'boundary-bindings.draft.json',E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json',E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json',E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json']))
check('census covers precisely every canonical pin',set(census['leaves'])==set(new['input_refs'])and len(census['leaves'])==2988)
check('sum below2GiB and each regular single-link leaf below256MiB',sum(v['size']for v in census['leaves'].values())==1343321300==census['total_stat_bytes']and census['total_stat_bytes']<2*2**30 and all(v['size']<256*2**20 and v['nlink']==1 for v in census['leaves'].values())and len(new['input_refs'])<8192)
check('proof and full completion remain false',new['proof_acceptance']is False and new['full_port_complete']is False)
r={'schema':'persistent_string_promotion_v9_final_binding_metadata_equation_checks_v1','check_count':len(checks),'checks':checks,'all_passed':True,'no_actual_payload_reads':True,'no_actual_prepare_called':True,'proof_acceptance':False,'full_port_complete':False}
p=H/'final-binding-checks.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps({'checks':len(checks),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
