"""Freeze independent component-only review. Combined integration is separate."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent;checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def put(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 checked[str(p)]=hashlib.sha256(b).hexdigest();return ref(p)
reports=[]
for n,h,count in [('component-review.json','ccf93210a92f5e49e8e0fd8660793eb2f98586e1ab20875785d00e3057b624aa',80),('terminal-freeze-review.json','ab5dbb25de3b7265d49c37a5ebc39bf0620166ad19d2c2840f80b6fb3d052c23',25)]:
 d=doc(H/n,h);assert d['checks_passed']==count and d['production_integration_review_passed']is False and d['proof_acceptance']is d['full_port_complete']is False
 for p,sha in d['checked_files'].items():read(p,sha)
 reports.append(ref(H/n))
for n in ['DESIGN_FINDINGS.md','review-components.py','review-components-v2.py','component-attempt01-tool-collection.json','component-attempt02-tool-collection.json','review-terminal-and-freeze.py','terminal-freeze-tool-collection.json','freeze-components.py']:read(H/n)
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
summary=put(H/'component-summary.json',{'schema':'promotion_v11_independent_component_summary_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':stamp,'component_source_review_passed':True,'blocking_findings_for_component_scope':[],'independent_checks_passed':105,'reports':reports,'checked_files':dict(checked),'resolved_design_findings':['Static provenance supports snapshot.file and bound-only bind(retain=False) without wrapping current canonical Pool.','Both new sessions require all observed controls and raw ancestry identities; incomplete future histories reject.'],'preserved_review_failure':'967029 naive first-substring route ordering check matched preceding session-key classification; exact dispatch-branch check corrected in additive v2,082a4f passed.','scope':'Frozen source components only:105 checks and complete44-file author closure. Actual physical input verification, preparation, scan, compilation, archive and proof operations were not performed. Guard/outer/materializer integration is not cleared by this component record.','production_integration_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
manifest=put(H/'component-peer-manifest.json',{'schema':'promotion_v11_independent_component_manifest_v1','checked_files':dict(checked),'summary':summary,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'component-peer-freeze.json',{'schema':'promotion_v11_independent_component_freeze_v1','manifest':manifest,'summary':summary,'independent_checks_passed':105,'production_integration_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'summary':summary,'manifest':manifest,'freeze':freeze,'checks':105,'checked_files':len(checked),'production_integration_review_passed':False,'full_port_complete':False},sort_keys=True))
