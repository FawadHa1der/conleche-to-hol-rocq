"""Seal source-only capture successor; actual binding remains an external input."""
import hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v4';OLD=E/'persistent-string-promotion-boundary-preparation-source-v3'
def enc(o):return (json.dumps(o,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def seal(p,o):
 b=enc(o)
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names='CONTRACT.md build-v4.py build-v4.attempt01.py builder-attempt01-refusal.json builder-fix-tests.json build-tool-collection.json build.stdout.json build.stderr.txt prepare.py command-template.json terminal-collection-contract.json root-request-template.json conservation.json source-generation.json test-fictional.py fictional-test-adaptation.json fictional-results-final.json fictional-tests-tool-collection.json fictional-tests.stdout.json fictional-tests.stderr.txt freeze-source.py'.split()
paths=[H/n for n in names]+[OLD/n for n in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','test-fictional.py','CONTRACT.md')]+[
 E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py',E/'persistent-string-promotion-boundary-builder-source-v5/manifest.json',E/'persistent-string-promotion-boundary-builder-source-v5/freeze.json',
 C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json',C/'persistent-string-promotion-boundary-builder-independent-source-review-v5.json',
 E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v2.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json',E/'persistent-string-promotion-boundary-preparation-source-clarification-v1.json']
assert len(paths)==len(set(paths));checked={str(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in paths}
generation=json.loads((H/'source-generation.json').read_bytes());test=json.loads((H/'fictional-results-final.json').read_bytes())
assert test['total']==45 and test['actual_binding_read']is False and test['actual_full_preparation_accepted']is False
for key in ('source','command_template','terminal_contract','root_request_template'):
 ref=generation[key];assert checked[ref['path']]==ref['sha256']
assert generation['expected_input_count']==4282 and generation['expected_input_bytes']==1432216344 and generation['binding']['sha256']=='6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58'
manifest=seal(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_preparation_source_manifest_v4','checked_files':checked,
 'externally_declared_binding':generation['binding'],'declared_input_count':4282,'declared_input_bytes':1432216344,
 'actual_binding_or_payload_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=seal(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_preparation_source_freeze_v4','manifest':manifest,
 'source':generation['source'],'thirteen_assignments_changed':True,'all_twenty_five_definitions_and_other_AST_unchanged':True,
 'author_fictional_checks':45,'builder_source_fix_checks':4,'actual_prepare_or_capture_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=seal(C/'persistent-string-promotion-boundary-preparation-source-candidate-v4.json',{'schema':'persistent_string_promotion_boundary_preparation_source_candidate_v4','status':'source_frozen_pending_independent_and_root_clearance',
 'source':generation['source'],'manifest':manifest,'freeze':freeze,'command_template':generation['command_template'],'terminal_contract':generation['terminal_contract'],'root_request_template':generation['root_request_template'],
 'binding':generation['binding'],'expected_input_count':4282,'expected_input_bytes':1432216344,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':generation['source'],'source_control_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
