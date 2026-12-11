"""Freeze the actual writer source candidate and finite source evidence; no runtime operations."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).parent;R=H.parents[3];checked={};sizes={}
def add(p,h=None):
 p=Path(p);p=p if p.is_absolute()else R/p;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,str(p)
 if str(p)in checked:assert checked[str(p)]==d
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
generation=json.loads(add(H/'source-generation.json'));candidate_tests=json.loads(add(H/'candidate-test-results.json'));generator_tests=json.loads(add(H/'generator-test-results.json'))
for record in (generation,candidate_tests,generator_tests):
 for p,h in record['checked_source_files'].items():add(p,h)
assert candidate_tests['check_count']==53 and generator_tests['check_count']==59
assert candidate_tests['actual_writer_main_executed']is False and generation['actual_prepare_materialize_capture_scan_gate_job_performed']is False
assert generation['all32_definitions_byte_identical']is True and generation['changed_functions']==[] and len(generation['changed_assignments'])==14
owned=[]
for p in sorted(H.iterdir()):
 if p.name in ('manifest.json','freeze.json','freeze-tool-collection.json'):continue
 assert p.is_file();b=add(p);owned.append(str(p))
 if p.suffix=='.py':ast.parse(b)
manifest={'schema':'promotion_gate_writer_v3_source_manifest_v1','checked_files':checked,'file_sizes':sizes,'file_count':len(checked),'owned_files':owned,'runtime_input_map_read':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'manifest.json'
with p.open('x')as f:json.dump(manifest,f,indent=2,sort_keys=True);f.write('\n')
manifest_ref={'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
freeze={'schema':'promotion_gate_writer_v3_source_freeze_v1','manifest':manifest_ref,'source':generation['source'],'templates':{n:{'path':str(H/n),'sha256':checked[str(H/n)]}for n in ('command-template.json','root-request-template.json','guard-command-template.json','terminal-collection-contract.json')},'author_generator_fictional_checks':59,'author_actual_candidate_source_checks':53,'source_definitions_byte_identical':32,'changed_assignments':generation['changed_assignments'],'independent_source_review':None,'root_source_review':None,'actual_writer_main_executed':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'source_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'freeze.json'
with p.open('x')as f:json.dump(freeze,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'manifest':manifest_ref,'freeze':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'source':generation['source'],'file_count':len(checked),'owned_files':len(owned),'author_checks':112,'full_port_complete':False}))
