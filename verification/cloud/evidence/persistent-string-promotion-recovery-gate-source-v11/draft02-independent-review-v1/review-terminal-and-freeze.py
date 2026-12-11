"""Finite frozen-source closure and pure exact64642 terminal review."""
import ast,copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11/draft02';O=Path(__file__).parent
checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):assert v,n;checks.append(n)
freeze=doc(H/'component-freeze.json','6d4a9ac4444966bbdb7c9a7178b28b7765553fa74c258f50b64519ce0dfbfc13')
manifest=doc(H/'component-manifest.json','0638f38c21791c9c5bd703bb66464b28b59e8dca4808ea6d669e426f95474b5d')
total=0
for p,row in manifest['files'].items():
 b=read(p,row['sha256']);assert len(b)==row['bytes'];total+=len(b)
check('entire frozen44-file359604-byte component closure',len(manifest['files'])==44==freeze['component_files']and total==359604==freeze['component_bytes'])
check('source-only freeze authority remains false',all(freeze[k]is False for k in ('actual_prepare_scan_archive_compiler_audit_executed','compiler_launch_authorized','execution_authorization','full_port_complete','production_guard_outer_materializer_generated','proof_acceptance','runtime_gate_absence_boundary_required_in_source')))
hs=read(H/'recovery_operational_v11.draft.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode()
old=read(H.parent/'draft01/recovery_operational_v11.draft.py','c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42').decode()
def named(s,n):return ast.get_source_segment(s,next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)and x.name==n))
check('narrow receipt -15 function byte-identical to reviewed held draft',named(hs,'v11_receipt_exit')==named(old,'v11_receipt_exit'))
ns={'__name__':'pure_frozen_helper_terminal_review'};exec(compile(hs,'<frozen helper definitions only>','exec'),ns)
post=read(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
collection=doc(E/'persistent-string-promotion-generation5-preservation-actual-v1/tool-terminal-collection.json','b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c')
outcome=doc(E/'persistent-string-promotion-generation5-preservation-actual-v1/outer-outcome.json','51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf')
template=doc(E/'persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8')
argv=list(template['argv']);assert argv[-1]is None;argv[-1]='49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'
validate=ns['v11_generation5_collection_validator'](post)
check('actual retained64642 terminal passes pure exact specialization',validate(collection,argv,outcome)==collection['tool_result']['output'])
changes=[('wrong session',lambda c:c.update(session_id=64643)),('boolean session',lambda c:c.update(session_id=True)),('null session',lambda c:c.update(session_id=None)),('lost empty poll',lambda c:c['collections'].pop(0)),('poll order',lambda c:c['collections'].reverse()),('wrong chunk',lambda c:c['collections'][0]['tool_result'].update(chunk_id='wrong')),('invented poll UTC',lambda c:c['collections'][0].update(recorded_utc='2026-12-11T01:14:10+00:00')),('wrong dispatch',lambda c:c['start']['arguments'].update(cmd='true')),('wrong poll session',lambda c:c['collections'][0]['arguments'].update(session_id=1)),('poll input',lambda c:c['collections'][0]['arguments'].update(chars='x')),('early exit',lambda c:c['collections'][0]['tool_result'].update(exit_code=0)),('nonzero exit',lambda c:c['collections'][-1]['tool_result'].update(exit_code=1)),('still running terminal',lambda c:c['collections'][-1]['tool_result'].update(session_id=64642)),('top-last differs',lambda c:c['tool_result'].update(exit_code=1)),('stdout mismatch',lambda c:c['collections'][-1]['tool_result'].update(output='{}\n')),('unknown raw field',lambda c:c['collections'][0]['tool_result'].update(invented=True)),('negative elapsed',lambda c:c['collections'][0]['tool_result'].update(wall_time_seconds=-1)),('proof accepted',lambda c:c.update(proof_acceptance=True)),('collection predates outcome',lambda c:c.update(recorded_utc='2026-12-11T01:14:00+00:00'))]
for name,mut in changes:
 c=copy.deepcopy(collection);mut(c)
 try:validate(c,argv,outcome)
 except (ValueError,KeyError,TypeError,IndexError):check('reject '+name,True)
 else:raise AssertionError('unexpected acceptance '+name)
try:ns['v11_generation5_collection_validator'](post+b'\n')
except ValueError:check('reject changed shared validator bytes',True)
else:raise AssertionError('changed validator accepted')
check('new schema routes before fallback even with changed session',ns['v11_generation5_job']({'collection_schema':ns['V11_G5_COLLECTION_SCHEMA'],'session_id':64643}))
read(Path(__file__))
result={'schema':'promotion_v11_draft02_independent_terminal_source_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'component_review_passed':True,'checks_passed':len(checks),'checks':checks,'checked_files':checked,'scope':'All44 frozen source/metadata files authenticated; pure new collection specialization tested on retained actual terminal plus19 hostile variants and mutated-validator rejection. Receipt exception is byte-identical to reviewed HELD draft. No actual generation5 route with payload readers, process scan, preparation, worker, archive or proof execution. No per-poll clock timestamps invented.','original_runtime_payload_map_dereferenced':False,'production_integration_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'terminal-freeze-review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(checked),'full_port_complete':False}))
