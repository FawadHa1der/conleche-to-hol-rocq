"""Freeze explicit source/control records; never read binding or selected input leaves."""
import hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v3';OLD=E/'persistent-string-promotion-boundary-preparation-source-v2'
selection=E/'persistent-string-promotion-boundary-selection-v4';materializer=E/'persistent-string-promotion-boundary-builder-source-v4'
assert len(sys.argv)==3 and all(re.fullmatch('[0-9a-f]{64}',h) for h in sys.argv[1:])
selection_manifest_sha,selection_freeze_sha=sys.argv[1:]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def checked(p,h=None):
 raw=Path(p).read_bytes();assert len(raw)<64*2**20
 if h is not None:assert sha(raw)==h,str(p)
 return raw
def save(p,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with p.open('xb') as f:f.write(raw)
 return {'path':str(p),'sha256':sha(raw)}
conservation=json.loads(checked(H/'conservation.json'))
source_sha=conservation['successor']['sha256'];root_review=conservation['materializer_root_source_review']
own='build-source.py prepare.py exact-source-dispatch-guard.py.txt root-request-template.json command-template.json terminal-collection-contract.json prepare-delta.diff conservation.json test-fictional.py fictional-results-final.json test-conservation.py conservation-test-results.json source-tool-collection.json CONTRACT.md freeze-source.py'.split()
expected={
 str(H/'prepare.py'):source_sha,
 str(OLD/'prepare.py'):'abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e',
 str(OLD/'manifest.json'):'b7f85c75233704d1426ba4b188698a3a1133a57442abfcd8946754278ac3b292',
 str(OLD/'freeze.json'):'e449504dc3b1b7d894e50102a47b5238776e09a31bb1659f40e578d58aae0990',
 str(OLD/'CONTRACT.md'):'c29394f39b97dec930788d5f3c8614a8ee32a6ed4d378dbe0f002f96cf6fc642',
 str(C/'persistent-string-promotion-boundary-preparation-source-candidate-v2.json'):'aa6a008038ecf335e36592322088d71f00860b8143e5ba90f3a90f58e54f3453',
 str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json'):'8cb3c4cafcc9e44c9ec4d5fc65cfd9650d1074e0068fdf1bd0bb6dcc11bdbf8f',
 str(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v2.json'):'7a3f0941a0cb6f04e45a1fe46789456be8ac2c631cd4e845e0e763543da0b2b4',
 str(E/'persistent-string-promotion-boundary-preparation-source-clarification-v1.json'):'f16935c5e1c4d0d365116e60874370fa9d10f1d7b3d3c19e4beaa2ec0ec75b7f',
 str(materializer/'materialize_boundary.py'):'b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5',
 str(materializer/'manifest.json'):'f1ef79bfc85a227de87693186ce979e1f4555f366e896c0ae253928fdff96e64',
 str(materializer/'freeze.json'):'b0085461b2da57ca26e10e76a1d30d7da7af2577f93baa075476a63aa4a50376',
 root_review['path']:root_review['sha256'],
 str(selection/'manifest.json'):selection_manifest_sha,str(selection/'freeze.json'):selection_freeze_sha,
 str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'):'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
}
old_manifest=json.loads(checked(OLD/'manifest.json',expected[str(OLD/'manifest.json')]))
for name in ('test-fictional.py','command-template.json','root-request-template.json','terminal-collection-contract.json','exact-source-dispatch-guard.py.txt'):
 expected[str(OLD/name)]=old_manifest['checked_files'][str(OLD/name)]
pins={p:sha(checked(p,h)) for p,h in expected.items()}
for name in own:
 p=H/name;pins[str(p)]=sha(checked(p,expected.get(str(p))))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
tests=json.loads(checked(H/'fictional-results-final.json'));extra=json.loads(checked(H/'conservation-test-results.json'))
assert(tests['total'],tests['positive'],tests['refusal'])==(45,11,34) and tests['actual_bound_input_bytes_read'] is False
assert extra['total']>=50 and extra['operational_functions_invoked'] is False
tool_collection=json.loads(checked(H/'source-tool-collection.json'));assert tool_collection['unexpected_failed_calls']==[] and all(x['tool_result']['exit_code']==0 for x in tool_collection['successful_calls'])
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_preparation_source_manifest_v3','checked_files':pins,'file_count':len(pins),
 'fictional_check_count':45,'source_conservation_check_count':extra['total'],'unchanged_function_count':24,'unchanged_class_count':1,'changed_assignment_count':13,
 'read_scope':'explicit source, source-review and selection manifest/freeze records only; no map traversal or binding/payload reads',
 'actual_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'actual_full_preparation_accepted':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_preparation_source_freeze_v3','manifest':manifest,'source':ref(H/'prepare.py'),
 'fictional_check_count':45,'source_conservation_check_count':extra['total'],'baseline_source':ref(OLD/'prepare.py'),
 'actual_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'actual_full_preparation_accepted':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'persistent-string-promotion-boundary-preparation-source-candidate-v3.json',{
 'schema':'persistent_string_promotion_boundary_preparation_source_candidate_v3','scope':'constant-only V4 materializer and bindings-v9 successor; all25 capture definitions unchanged',
 'source':ref(H/'prepare.py'),'contract':ref(H/'CONTRACT.md'),'manifest':manifest,'freeze':freeze,
 'baseline_source':ref(OLD/'prepare.py'),'baseline_root_source_review':ref(C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json'),
 'baseline_independent_source_review':ref(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v2.json'),
 'selection_manifest':ref(selection/'manifest.json'),'selection_freeze':ref(selection/'freeze.json'),
 'materializer':conservation['materializer'],'materializer_root_source_review':root_review,
 'root_request_template':ref(H/'root-request-template.json'),'command_template':ref(H/'command-template.json'),'terminal_collection_contract':ref(H/'terminal-collection-contract.json'),
 'fictional_check_count':45,'source_conservation_check_count':extra['total'],'expected_input_count':conservation['expected_input_count'],
 'expected_input_bytes':conservation['expected_input_bytes'],'unchanged_function_count':24,'unchanged_class_count':1,
 'actual_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'actual_full_preparation_accepted':False,
 'independent_source_review':None,'root_source_review':None,'actual_root_request':None,'actual_command_request':None,
 'actual_tool_terminal_collection':None,'actual_fixed_outputs':None,'ready':False,'execution_authorization':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
for p,h in pins.items():checked(p,h)
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':ref(H/'prepare.py'),'contract':ref(H/'CONTRACT.md'),
 'command_template':ref(H/'command-template.json'),'root_request_template':ref(H/'root-request-template.json'),'terminal_collection_contract':ref(H/'terminal-collection-contract.json'),
 'file_count':len(pins),'fictional_check_count':45,'source_conservation_check_count':extra['total'],
 'actual_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
