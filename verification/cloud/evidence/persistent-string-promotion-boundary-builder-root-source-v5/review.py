"""Root finalization review of the V5 materializer's two source references."""
import ast, datetime, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v5'
pins={}
def raw(p,sha=None):
 p=str(p);b=Path(p).read_bytes();h=hashlib.sha256(b).hexdigest()
 assert sha is None or h==sha,p
 assert p not in pins or pins[p]==h,p
 pins[p]=h;return b
def doc(p,sha=None):return json.loads(raw(p,sha))
def deref(v):return doc(v['path'],v['sha256'])
candidate=doc(C/'persistent-string-promotion-boundary-builder-source-candidate-v5.json','4df29eefe1c6c4ee075797a65318e72b49ba5078d8bd5dd22f6c3a9cdd98f277')
peerpath=C/'persistent-string-promotion-boundary-builder-independent-source-review-v5.json'
peer=doc(peerpath,'edbfbac5c270a1840e88bd35fc28ce4d2209b757b58dd5b435291652f7630f6c')
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['source']==candidate['source'] and peer['frozen_draft']==candidate['frozen_draft']
for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert peer[k] is candidate[k] is False
manifest=deref(candidate['manifest']);deref(candidate['freeze'])
for mapping in (peer['checked_files'],manifest['checked_files']):
 for p,h in mapping.items():raw(p,h)
before=raw(candidate['frozen_draft']['path'],candidate['frozen_draft']['sha256']).decode()
after=raw(candidate['source']['path'],candidate['source']['sha256']).decode()
def split(text):
 tree=ast.parse(text);nodes=[n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets)];assert len(nodes)==1;n=nodes[0]
 lines=text.splitlines(keepends=True)
 return ast.literal_eval(n.value),''.join(lines[:n.lineno-1]+lines[n.end_lineno:]),[ast.dump(x,include_attributes=False) for x in tree.body if x is not n]
old,oldrest,oldast=split(before);new,newrest,newast=split(after)
assert oldrest==newrest and oldast==newast
assert [k for k in old if old[k]!=new[k]]==['source_root','source_peer']
assert old['source_root'][1] is old['source_peer'][1] is None
for k in ('source_root','source_peer'):
 assert new[k]==(peer[k]['path'],peer[k]['sha256'])
 value=deref(peer[k]);assert value['source_review_passed'] is True and value['blocking_findings']==[]
 assert value['execution_authorization'] is value['proof_acceptance'] is value['full_port_complete'] is False
assert peer['source_root']['sha256']=='6b2d66761dccf5d2a4ed408e90bf4e306ad2d22618c76d7f5fe9230c7de82f23'
assert peer['source_peer']['sha256']=='df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561'
raw(__file__)
review=dict(schema='persistent_string_promotion_boundary_builder_root_source_review_v5',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 source_review_passed=True,blocking_findings=[],source=candidate['source'],frozen_draft=candidate['frozen_draft'],
 independent_source_review={'path':str(peerpath),'sha256':pins[str(peerpath)]},checked_files=dict(sorted(pins.items())),
 only_changed_source_refs=['source_root','source_peer'],all_bytes_outside_sources_assignment_unchanged=True,all_other_module_ast_unchanged=True,
 output_generation='persistent-string-promotion-boundary-bindings-v5',actual_full_preparation_accepted=False,gate_issued=False,
 compiler_launch_authorized=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'
with out.open('x') as f:json.dump(review,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'checked_source_files':len(pins),'full_port_complete':False},sort_keys=True))
