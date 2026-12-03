from pathlib import Path
import argparse,hashlib,json,stat,subprocess
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');G=R/'port';L=G/'verification/logs'
a=argparse.ArgumentParser();a.add_argument('--output',required=True);args=a.parse_args();out=Path(args.output);assert not out.exists(),out
def rb(p):
 p=Path(p);assert stat.S_ISREG(p.lstat().st_mode),p;return p.read_bytes()
def sha(p):return hashlib.sha256(rb(p)).hexdigest()
def load(p):return json.loads(rb(p))
def pin(x):assert sha(x['path'])==x['sha256'],x
p=L/'hol-native-promise-force-save-proposal-v2.json';q=load(p);pin(q['prior_proposal']);old=load(q['prior_proposal']['path'])
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=G,text=True).strip()==q['required_prior_head']==old['required_prior_head']
assert q['prior_proposal']['sha256']=='8e660a056c7f2dcfbf22e4cb9be0338fd2bd8f064a52666dea03549fd6df08da'
assert q['original_file_count']==len(old['files'])==499
files=old['files']+q['additive_files'];assert len({x['path']for x in files})==len(files)==q['file_count']
for x in files:
 f=G/x['path'];assert str(f)==x['absolute_path'];assert sha(f)==x['sha256'] and f.stat().st_size==x['bytes'],f
 assert f.suffix not in ['.cmo','.cmi','.vo','.vok','.vos'] and f.name not in ['queue','ack','active.pid'],f
assert sum(x['bytes']for x in files)==q['total_bytes']
for key in ['endpoint_root_report','proposed_record','resource_addendum','reviewer']:pin(q[key])
assert q['endpoint_root_report']['sha256']==old['endpoint_agent_report']['sha256']=='a2b8562f4c98d285310270227bf84df0b5c22eff47bb1a77abe37f9ece26f246'
assert q['resource_addendum']['sha256']=='d73fb8de3ed7006be37cc33ad4747e6c3845aea4be163917e1edeaa01c6e0768'
record=load(q['proposed_record']['path']);assert record['root_review_required'] is False and record['full_port_complete'] is False
assert record['current_native_retained']==16 and record['linux_terminal_historical']==48
assert record['preserved_force_failed_requests']==4 and record['source_prelaunch5_not_a_proof_failure']
archive=load(old['runtime_archive']['path']);pin(old['runtime_archive'])
for x in archive['files']:assert sha(x['path'])==sha(x['original'])==x['sha256'],x
for x in archive['binary_objects_retained_at_original_paths']:pin(x)
assert all(x['content_not_read']for x in archive['excluded_nonregular'])
assert q['unchanged_endpoint_proof_scope']==old['scope'] and q['unchanged_guards']==old['guards']
assert q['no_shared_record_or_git_mutation'] and q['cache_drafts_uncompiled']
result=dict(status='passed_exact_host_save_proposal_read_only_no_live_or_proof_action',proposal_sha256=sha(p),required_prior_head=q['required_prior_head'],files_checked=len(files),bytes_checked=q['total_bytes'],runtime_archived_files_checked=len(archive['files']),compiled_binary_objects_verified_not_for_git=len(archive['binary_objects_retained_at_original_paths']),excluded_nonregular_contents_never_read=len(archive['excluded_nonregular']),independent_root_endpoint_sha256=q['endpoint_root_report']['sha256'],resource_addendum_sha256=q['resource_addendum']['sha256'],source_admission_kib=record['guards']['source']['prelaunch_free_kib'],native_retained=16,linux_terminal_historical=48,force_failed_requests_preserved=4,source_prelaunch_stop_separate=True,cache_drafts_uncompiled=True,full_port_complete=False,record_and_git_actions=0)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
