from pathlib import Path
import argparse,hashlib,json,re,ast
P=Path('/tmp/x64-install-return-records-512m-proposal.json')
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def statements(s):return re.sub(r'\bProof\.(.*?)\bQed\.','Proof. <proof-body> Qed.',s,flags=re.S)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);args=a.parse_args();out=Path(args.output);assert not out.exists()
assert sha(P)=='b4bda8330957ee86c5caa7b67b17754dc493b9945dd5ea74d28086d51a6fb5d4';p=json.loads(P.read_text())
for key in ['original_source_plan','original_proposal','original_helper','prospective_helper','exact_driver_diff']:assert sha(p[key])==p[key+'_sha256']
old=Path(p['original_helper']).read_text();new=Path(p['prospective_helper']).read_text();before,after=p['exact_replacement'];assert old.count(before)==new.count(after)==1;assert old.replace(before,after)==new
old_ast=ast.parse(old);new_ast=ast.parse(new)
old_functions={x.name:ast.dump(x,include_attributes=False) for x in old_ast.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
new_functions={x.name:ast.dump(x,include_attributes=False) for x in new_ast.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
assert old_functions==new_functions
assert p['original_guards']=={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['prospective_guards']==dict(p['original_guards'],rss_kib=524288)
assert p['prospective_prelaunch_actual_free_kib']==2621440==p['prospective_guards']['rss_kib']+p['prospective_guards']['host_actually_free_kib']
plan=json.loads(Path(p['original_source_plan']).read_text())
for name,source in plan['sources'].items():
 original=Path(plan['snapshot'])/(name+'.v');assert sha(original)==plan['source_hashes'][name];assert sha(source)==p['current_source_hashes'][name]
 assert statements(original.read_text())==statements(Path(source).read_text()),name
for path,h in p['evidence_sha256'].items():assert sha(path)==h,path
success={};peaks=[];completed=[]
for receipt,q in p['attempts'].items():
 assert sha(receipt)==q['receipt_sha256'];raw=json.loads(Path(receipt).read_text());assert raw['resource_stop'] is None and raw['monitor_error'] is None and raw['guards']==p['original_guards']
 assert raw['peak_rss_kib']==q['peak_rss_kib'];peaks.append(raw['peak_rss_kib'])
 if raw['exit_code']==0:
  name=raw['module'];assert name not in success
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(plan['work_directory'])/(name+ext))==raw[key]
  assert sha(plan['sources'][name])==raw['source_sha256'];success[name]=raw;completed.append(raw['peak_rss_kib'])
assert set(success)==set(p['preserved_successful_pairs']) and len(success)==6 and len(peaks)==9
assert max(completed)==240960 and max(peaks)==255728 and 2*max(peaks)<524288
assert p['pending_modules']==['AguaLInstallDispatchRecords','AguaLInstallStepGoRecords']
assert p['execution_authorized'] is False
report={'status':'Prospective cohort-only tighter cap metadata passed; no compiler or guard mutation executed','proposal_sha256':sha(P),'original_helper_sha256':p['original_helper_sha256'],'prospective_helper_sha256':p['prospective_helper_sha256'],'all_driver_function_ASTs_unchanged':True,'only_driver_delta':p['exact_replacement'],'six_successful_pairs_replayed':True,'nine_attempt_peaks_replayed':peaks,'largest_completed_peak_kib':max(completed),'largest_any_attempt_peak_kib':max(peaks),'prospective_guards':p['prospective_guards'],'prospective_admission_kib':p['prospective_prelaunch_actual_free_kib'],'pending_modules':p['pending_modules'],'risk':p['risk'],'sampling_caveat':p['peak_assessment']['sampling_caveat'],'full_port_complete':False}
out.write_text(json.dumps(report,indent=2)+'\n');print(sha(out));print(json.dumps(report,indent=2))
