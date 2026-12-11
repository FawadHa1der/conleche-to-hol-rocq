"""Finite source/control sealing only; no actual runtime inputs are opened."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-final-absence-source-v4';W=E/'persistent-string-promotion-gate-materialization-source-v2'
def put(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
shared=[A/n for n in ('build-successors.py','build.stdout.json','build.stderr.txt','build-tool-collection.json','test-command-routing.py','command-routing-results.json','routing.stdout.json','routing.stderr.txt','routing-tool-collection.json','freeze-successors.py')]
names_a='collector.py command-template.json root-disposition-template.json terminal-collection-contract.json source-generation.json conservation.json collector-delta.diff CONTRACT.md test-fictional.py fixture-adaptation.json fictional-results.json fictional.stdout.json fictional.stderr.txt fictional-tool-collection.json'.split()
names_w='materialize.py command-template.json root-request-template.json terminal-collection-contract.json guard-command-template.json source-generation.json conservation.json materialize-delta.diff CONTRACT.md'.split()
extras_a=[E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py',C/'persistent-string-promotion-recovery-root-source-review-v10.json',C/'persistent-string-promotion-recovery-independent-source-review-v10.json']
source_pins={}
tree=__import__('ast').parse((A/'collector.py').read_bytes())
scope={'Path':Path}
for n in tree.body:
 if isinstance(n,__import__('ast').Assign)and all(isinstance(t,__import__('ast').Name)for t in n.targets):
  exec(compile(__import__('ast').Module(body=[n],type_ignores=[]),'source-constants','exec'),scope)
source_pins=scope['SOURCE_PINS'];extras_a += [Path(p)for p in source_pins]
extras_w=[E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py',C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json',C/'persistent-string-promotion-boundary-builder-independent-source-review-v5.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v2.json',E/'persistent-string-promotion-recovery-gate-source-v10/guard-command-template.json']
assert json.loads((A/'fictional-results.json').read_bytes())['total']==45
assert json.loads((A/'command-routing-results.json').read_bytes())['total']==12
out={}
for label,p,names,old,oldnames,extras,version in [('absence',A,names_a,E/'persistent-string-promotion-final-absence-source-v3',('collector.py','command-template.json','root-disposition-template.json','terminal-collection-contract.json','test-fictional.py'),extras_a,4),('writer',W,names_w,E/'persistent-string-promotion-gate-materialization-source-v1',('materialize.py','command-template.json','root-request-template.json','terminal-collection-contract.json'),extras_w,2)]:
 paths=list(dict.fromkeys([p/n for n in names]+shared+[old/n for n in oldnames]+extras))
 pins={str(q):hashlib.sha256(q.read_bytes()).hexdigest()for q in paths}
 if label=='absence':
  for q,d in source_pins.items():assert pins[q]==d
 generation=json.loads((p/'source-generation.json').read_bytes());source=generation['source'];assert pins[source['path']]==source['sha256']
 cons=json.loads((p/'conservation.json').read_bytes())
 manifest=put(p/'manifest.json',{'schema':'persistent_string_promotion_'+label+'_source_manifest_v'+str(version),'checked_files':pins,'file_count':len(pins),'actual_runtime_read_or_execution':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=put(p/'freeze.json',{'schema':'persistent_string_promotion_'+label+'_source_freeze_v'+str(version),'manifest':manifest,'source':source,'assignment_changes':len(cons['changed_assignments']),'unchanged_definitions':len(cons['unchanged_definitions']),'changed_functions':cons['changed_functions'],'shared_command_routing_checks':12,'fictional_collector_checks':45 if label=='absence'else None,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 name='persistent-string-promotion-final-absence-source-candidate-v4.json'if label=='absence'else'persistent-string-promotion-gate-materialization-source-candidate-v2.json'
 candidate=put(C/name,{'schema':'persistent_string_promotion_'+label+'_source_candidate_v'+str(version),'manifest':manifest,'freeze':freeze,'source':source,'templates':generation['templates'],'source_only':True,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
 out[label]={'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':source,'checked_files':len(pins)}
print(json.dumps(out,sort_keys=True))
