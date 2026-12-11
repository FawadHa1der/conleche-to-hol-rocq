"""Root exact retained refusal diagnosis; source and metadata reads only."""
import datetime,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'final-boundary-review-source-v5');O=E/(P+'final-boundary-review-root-launch-v7');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
source=raw(H/'review.py','49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920')
ns={'__name__':'root_inert_refusal_source_inspection','__file__':str(H/'review.py')};exec(compile(source,str(H/'review.py'),'exec'),ns)
reviewpath=C/(P+'final-boundary-review-root-source-review-v5.json');review=doc(reviewpath,'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6')
peerpath=C/(P+'final-boundary-review-independent-source-review-v5.json');peer=doc(peerpath,'147614f9a08a39e6976df693acc8ebaedeeae280663ba86934aed60528d1faa1')
capsulepath=C/(P+'final-boundary-review-root-capsule-v7.json');capsule=doc(capsulepath,'ef9d2e65f79bac7ac216d0d6b2aba9c75e58a03ca9c265fa90455d71dac1ac6e')
required={str(ns['SELF']):checked[str(H/'review.py')],**{str(p):h for p,h in ns['SOURCES'].values()},**ns['BOOTSTRAP_SOURCES']}
assert len(required)==15 and len(capsule['input_refs'])==13467
assert all(capsule['input_refs'].get(p)==h for p,h in required.items())
missing={p:h for p,h in required.items()if p not in review['checked_files']};mismatch={p:h for p,h in required.items()if p in review['checked_files']and review['checked_files'][p]!=h}
assert missing==ns['BOOTSTRAP_SOURCES']and len(missing)==3 and mismatch=={}
for p,h in required.items():raw(p,h)
collection=doc(O/'tool-terminal-collection.json');start=doc(O/'start.json');request=doc(O/'command-request.json')
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_final_boundary_review_actual_tool_terminal_collection_v1'
assert collection['start']==start and set(start)=={'tool','arguments','tool_result'}and start['tool']=='exec_command'
assert collection['session_id']is None and collection['collections']==[]and collection['direct_tool_terminal_collected']is True
assert collection['tool']==start['tool']and collection['arguments']==start['arguments']==request['arguments']and collection['tool_result']==start['tool_result']
terminal=start['tool_result'];assert terminal['exit_code']==1 and 'session_id'not in terminal and terminal['chunk_id']=='638ed7'
argv=doc(H/'command-template.json')['argv'];assert argv[-1]is None;argv[-1]=checked[str(capsulepath)]
assert shlex.split(start['arguments']['cmd'])==argv and start['arguments']['workdir']==str(R)
stdout=raw(O/'retained-refusal-stdout.json');assert stdout.decode()==terminal['output'];outcome=json.loads(stdout)
assert outcome['status']=='failed'and outcome['files']=={}and outcome['source']==ref(H/'review.py')and outcome['capsule']==ref(capsulepath)
assert outcome['error']=={'type':'ValueError','message':'source clearance omits exact implementation'}
assert all(outcome[k]is False for k in ('headroom_admitted_for_review_only','actual_preparation_and_scan_terminals_verified','full_production_prepare_replayed','two_complete_independent_reads','gate_issued','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete'))
assert not ns['OUT'].exists()and not ns['REPORT'].exists()and not ns['GATE'].exists()
assert datetime.datetime.fromisoformat(outcome['started_utc'])<=datetime.datetime.fromisoformat(outcome['finished_utc'])<=datetime.datetime.fromisoformat(collection['recorded_utc'])
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_boundary_v7_root_refusal_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'failed_source_review':ref(reviewpath),'failed_independent_source_review':ref(peerpath),'failed_capsule':ref(capsulepath),'actual_tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'retained_stdout_outcome':ref(O/'retained-refusal-stdout.json'),'actual_session':None,'actual_terminal_exit_code':1,'exact_complete_synchronous_refusal_verified':True,'required_implementation_count':15,'missing_root_implementation_pins':missing,'mismatched_root_implementation_pins':mismatch,'all_required_pins_already_in_capsule':True,'root_review_complete_implementation_claim_refuted':True,'prior_root_review_not_authority_for_retry':True,'failure_before_output_generation_and_full_input_capture':True,'small_bootstrap_source_and_capsule_reads_occurred':True,'ordinary_proof_or_audit_job_created':False,'compiler_or_gate_started':False,'required_correction':'Preserve all frozen evidence; use fresh immutable source/review/capsule routes and independently check the exact issued review map against all runtime implementation pins. Preserve source_clearance unchanged.','proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-boundary-v7-root-refusal-disposition-v1.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_disposition':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'missing_bootstrap_count':len(missing),'full_port_complete':False}))
