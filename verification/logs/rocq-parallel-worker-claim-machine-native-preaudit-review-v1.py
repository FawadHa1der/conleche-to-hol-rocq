"""Read-only admission: exact eight successful firstchecks and original Main kernel monitor.
The helper's review-only branch hashes artifacts and exits before checker creation.
"""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
dump=lambda n:ast.dump(n,include_attributes=False)
def monitor(s):return next(n for n in ast.walk(ast.parse(s))if isinstance(n,ast.Try)and n.finalbody and any(isinstance(z,ast.While)for z in n.body))
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='51c67f769090abf35e0d7a147fd7b3c0fe79d1bfbf7844fc2c0849feceea86e1';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='2389587ae1f3a0679d52257eefb3a8b05c8006b7941183ec10fda350a19b2548'
Old=Path(p['predecessor_helper']);OP=Path(p['predecessor_proposal']);assert sha(Old)==p['predecessor_helper_sha256']=='1491000d4dff398307e738b30ea1bb686224a7efa7da32b75b9b6ed5fdf50ed0';assert sha(OP)==p['predecessor_proposal_sha256']=='d501884be537b3122cf854f21e9bb44d7d76047558428313d88a7f8332ebf44c';op=load(OP)
mods=['SourcePromiseSelectedQueuePrimitives','SourcePromiseSelectedCursorPrimitives','SourceParallelWorkerClaimMachine','SourceParallelWorkerClaimAllocation','SourceParallelWorkerClaimObservation','SourceParallelWorkerCursorAlignment','SourceParallelWorkerRecordAvailability','SourceParallelWorkerCounterAvailability']
assert p['new_modules']==list(p['new_objects'])==mods
expected=Old.read_text().replace(str(OP),str(P)).replace('4432','4440').replace('4430','4432').replace("['SourcePromiseRecordReplyShape', 'SourcePromiseSelectedRecordCall']",repr(mods)).replace('both2','all8').replace('pairs+2','pairs+8')
assert H.read_text()==expected and dump(monitor(expected))==dump(monitor(Old.read_text()))
assert p['prior_module_count']==4432 and p['module_count']==4440
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0';c=load(C)
assert c['module_count']==len(c['objects'])==4432 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required']and p['final_recursive_audit_required']and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment']and p['native_environment']['OCAMLRUNPARAM']=='o=20'and p['actual_free_kib_admission_floor']is None
assert p['command']==op['command'][:10]+[x for m in mods for x in['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit']and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation']and not p['compiler_or_kernel_launched']and not p['full_port_complete']
assert len(p['evidence_files'])==220
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='09a46e50b75bd86dcd6d6b20c58905bb611502cde711d42a3aff80d42d86b745';sp=load(SP)
Original=Path(sp['original_binding']);assert sha(Original)==sp['original_binding_sha256']=='ab277d6290b48817df7decad0d20b7c9e934dd1ea7e61163ce281d006c13c992';base=load(Original)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']and p['historical_status_note']==sp['historical_status_note']
assert 'Independent kernel acceptance remains pending' in p['historical_status_note']
assert sp['accepted_direct_provider_tables']==base['accepted_direct_provider_tables']and sp['new_source_dependencies']==base['fresh_dependency_order']and sp['literal_upstream_excerpts']==base['literal_upstream_excerpts']
CH=Path(sp['continuation_helper']);assert sha(CH)==sp['continuation_helper_sha256']=='9aec0d81b681c71cfeffea666f5df40809a6c05d876fc2b16e46bf07c2dec15c'
Q=Path(sp['continuation_proposal']);assert sha(Q)==sp['continuation_proposal_sha256']=='2feadd319b2efedbcfaf231404c695eb1749e4efc0974c123a8923dcc0ef8a42';q=load(Q)
scope={'re':re}
for node in ast.parse(CH.read_text()).body:
 if isinstance(node,ast.FunctionDef)and node.name in['mask','skeleton']:exec(compile(ast.Module(body=[node],type_ignores=[]),'<proof-mask-only>','exec'),scope)
ann=sp['approved_single_definition_annotation'];assert ann==q['approved_definition_annotation']and ann['module']==mods[-1]
assert ann['old']=='Definition busy table actor:=match table actor with'and ann['new']=='Definition busy(table:nat->option SourceParallelWorkerClaimMachine.Task)(actor:nat):=match table actor with'
assert sha(ann['review'])==ann['review_sha256']=='e1d1297593e44d04ea96224b25f79a0e53c657d0c1830b3781c0998fe585b1c9'
changed={};normalized={n:row['source_text']for n,row in base['sources'].items()};assert normalized[mods[-1]].count(ann['old'])==1;normalized[mods[-1]]=normalized[mods[-1]].replace(ann['old'],ann['new'])
for name in mods:
 before=normalized[name];after=sp['sources'][name]['source_text'];count=len(sp['sources'][name]['planned_theorems'])
 assert scope['skeleton'](before,count)==scope['skeleton'](after,count)
 aa=list(re.finditer(r'\bProof\.(.*?)\bQed\.',scope['mask'](before),re.S));bb=list(re.finditer(r'\bProof\.(.*?)\bQed\.',scope['mask'](after),re.S));changed[name]=[i+1 for i,(x,y)in enumerate(zip(aa,bb))if x[1]!=y[1]]
 assert Path(sp['sources'][name]['path']).read_text()==after and sha(sp['sources'][name]['path'])==sp['sources'][name]['sha256']
 assert sha(sp['sources'][name]['immutable_archive'])==sp['sources'][name]['archive_sha256']==sp['sources'][name]['sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',scope['mask'](after))
assert changed==sp['changed_proof_body_numbers']==dict(zip(mods,[[],[],[9,12],[1],[],[],[6],[12,20,21]]))
assert sum(len(row['planned_theorems'])for row in sp['sources'].values())==sp['proof_body_count']==85
for key,binding,label in[('final_source_diff',{n:r['source_text']for n,r in base['sources'].items()},'original-v5'),('proof_only_diff',normalized,'v5-plus-approved-busy-annotation')]:
 diff=''.join(''.join(difflib.unified_diff(binding[n].splitlines(True),sp['sources'][n]['source_text'].splitlines(True),fromfile=label+'/'+n+'.v',tofile='local-pass/'+n+'.v'))for n in mods)
 assert Path(p[key]).read_text()==diff and sha(p[key])==p[key+'_sha256']
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4440 and not set(mods)&set(c['objects'])
summary_path=Path(p['local_summary']);assert sha(summary_path)==p['local_summary_sha256']=='deb14d3d6141e6061676199e9c2f50eea247c8c62c9875ac11cb5d4b9f71baf0';summary=load(summary_path)
assert summary['new_objects']==p['new_objects']and summary['firstcheck_records']==p['firstcheck_records']and summary['attempt13_not_run_stopped_at_success']
passed={};attempt_receipts=[]
for num in range(1,13):
 receipt=L/(S+f'-firstcheck-attempt{num}-checkpoint.json');f=load(receipt);log=L/(S+f'-firstcheck-attempt{num}.log');text=log.read_text()
 assert f['helper_exited_and_reaped']and f['helper_exit_code']==(0 if num==12 else 1)and sha(log)==f['log_sha256']
 assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 rows=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT (-?\d+) seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',text,re.M|re.S);assert[n for n,code,*_ in rows if code=='0']==f['passed_modules']
 for name in f['passed_modules']:
  assert name not in passed;passed[name]=num;row=p['firstcheck_records'][name];pair=p['new_objects'][name]
  assert row['receipt']==str(receipt)and row['receipt_sha256']==sha(receipt)and row['overall_helper_exit_code']==f['helper_exit_code']and row['first_pass_attempt']==num
  assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':pair['source_sha256'],'.vo':pair['object_sha256']}
  assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
 for name in mods:
  snap=L/(S+f'-attempt{num}-'+name+'.v');assert snap.exists()
  if num>1:assert f['source_snapshots'][str(snap)]==sha(snap)
 if num>1:
  version=1 if num<=5 else 2 if num==6 else 3 if num<=9 else 4
  assert f['continuation_helper_sha256']==sha(L/(S+f'-continuation-v{version}.py'))and f['continuation_proposal_sha256']==sha(L/(S+f'-continuation-proposal-v{version}.json'))
  for prior,row in f['prior_attempts'].items():
   expected=L/(S+f'-firstcheck-attempt{prior}-checkpoint.json');assert row['receipt']==str(expected)and sha(expected)==row['receipt_sha256']
 attempt_receipts.append(sha(receipt))
assert passed==dict(zip(mods,[1,1,3,4,4,4,6,12]))
assert attempt_receipts[-1]=='fdbae234203343f0042e1287498a7bd8a80107385f2c6eb42309e5dca1b01579'
for suffix in['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+'-firstcheck-attempt13'+suffix)).exists()
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);z=R/'rocq'/(name+'.v');assert sha(z)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',z.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 assert sp['sources'][name]['sha256']==p['new_objects'][name]['source_sha256'];visit(name)
 for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
 for provider,pair in sp['accepted_direct_provider_tables'][name].items():
  assert c['objects'][provider]=={k:pair[k]for k in['source_sha256','object_sha256']}
  assert sha(pair['source_path'])==pair['source_sha256']and sha(pair['object_path'])==pair['object_sha256']
assert len(seen)==1718 and len(seen-set(mods))==1710
for e in sp['literal_upstream_excerpts']:
 assert sha(e['file']['path'])==e['file']['sha256']and ''.join(Path(e['file']['path']).read_text().splitlines(keepends=True)[e['first_line']-1:e['last_line']])==e['text']
for z in[R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not z.exists(),z
assert expected is not None
s=H.read_text();assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
assert review.stdout=='MAIN4440_METADATA_ONLY_PASS:4432 exact prior pairs+8 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'and review.stderr==''
result={'status':'main4440_eight_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'prior_pairs':4432,'new_pairs':p['new_objects'],'all_pairs':4440,'all_twelve_attempt_receipts':attempt_receipts,'all96_source_snapshots_preserved':True,'passed_module_first_attempts':passed,'no_passed_pair_rebuilt':True,'attempt13_absent_stopped_on_success':True,'changed_proof_body_numbers':changed,'only_nonproof_delta':ann,'evidence_files':220,'source_closure':1718,'old_provider_modules':1710,'copied_libraries':703,'native_runtime_artifacts':3705,'entire_helper_exact_count_module_baseline_derivative':True,'monitor_try_finally_AST_exact':True,'monitor_AST_sha256':hashlib.sha256(dump(monitor(s)).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_unchanged':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_shared_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'reviewer_sha256':sha(__file__)},indent=2))
