"""Independent read-only admission for the two typed-reply targets. No compiler or kernel."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-selected-record-call'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def monitor(s):return next(x for x in ast.walk(ast.parse(s))if isinstance(x,ast.Try)and x.finalbody and any(isinstance(z,ast.While)for z in x.body))
dump=lambda x:ast.dump(x,include_attributes=False)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
def mask(s):
 out=list(s);i=0
 while i<len(s):
  start=i
  if s.startswith('(*',i):
   depth=1;i+=2
   while depth:
    assert i<len(s)
    if s.startswith('(*',i):depth+=1;i+=2
    elif s.startswith('*)',i):depth-=1;i+=2
    else:i+=1
  elif s[i]=='"':
   i+=1
   while True:
    assert i<len(s)
    if s[i]=='"':
     if i+1<len(s)and s[i+1]=='"':i+=2
     else:i+=1;break
    else:i+=1
  else:i+=1;continue
  for j in range(start,i):
   if s[j]!='\n':out[j]=' '
 return ''.join(out)
def bodies(s):return list(re.finditer(r'\bProof\.(.*?)\bQed\.',mask(s),re.S))
def skeleton(s):
 matches=bodies(s);assert len(matches)==mask(s).count('Proof.')==mask(s).count('Qed.')==7
 parts=[];start=0
 for m in matches:
  a,b=m.span(1);parts.extend([s[start:a],'<PROOF-BODY>']);start=b
 return ''.join(parts)+s[start:]
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='d501884be537b3122cf854f21e9bb44d7d76047558428313d88a7f8332ebf44c';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='1491000d4dff398307e738b30ea1bb686224a7efa7da32b75b9b6ed5fdf50ed0'
old=Path(p['predecessor_helper']);assert sha(old)==p['predecessor_helper_sha256']=='fd93c4f081cc2a6b316559f740cb83949705a2b8e04c03b259e3bfd413d8dbac'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='95d41e5d71bffc16c9234dda2468b1d114bc0c110c1c9a5217b6205dac1e7f9b';op=load(OP)
mods=['SourcePromiseRecordReplyShape','SourcePromiseSelectedRecordCall'];assert p['new_modules']==list(p['new_objects'])==mods
assert H.read_text()==old.read_text().replace(str(OP),str(P)).replace('4430','4432').replace('4428','4430').replace("['SourcePromiseConcreteRecordStep', 'SourcePromiseSelectedRecordInstructions']",repr(mods))
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
assert p['module_count']==4432 and p['prior_module_count']==4430
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d';c=load(C)
assert c['module_count']==len(c['objects'])==4430 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required']and p['final_recursive_audit_required']and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment']and p['native_environment']['OCAMLRUNPARAM']=='o=20'and p['actual_free_kib_admission_floor']is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit']and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation']and not p['compiler_or_kernel_launched']and not p['full_port_complete']
assert len(p['evidence_files'])==42
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='8b408c8b50c1c8ced07dd91396fe1717195ba866f0bef08eabe8f24d85a98327';sp=load(SP)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']
assert p['historical_status_note']==sp['historical_status_note']and 'independent kernel acceptance is pending' in p['historical_status_note']
first=load(sp['original_binding']);base=load(sp['statement_baseline_binding'])
assert sha(sp['original_binding'])==sp['original_binding_sha256']=='1e265e213adacf821a37952604f0a300d7c51d061cee156f373c11060067e66b'
assert sha(sp['statement_baseline_binding'])==sp['statement_baseline_binding_sha256']=='4d7039610fb84b4762435011807e808afdea071fdb7d3108b6ead72d0211686b'
assert sha(sp['continuation_proposal'])==sp['continuation_proposal_sha256']=='496458abbb4b81e6321f5ebae545d9230db880961663a9fe684cf08de1372d91'
assert sha(sp['continuation_helper'])==sp['continuation_helper_sha256']=='648ac2ddf6c07a3d0a13b460452b13d9321b537d80884413cff5cbe52df3e398'
assert sp['accepted_direct_provider_tables']==base['exact_provider_tables']and sp['explicit_remaining_boundaries']==base['remaining_obligations'][1:]
correction=base['correction'];assert correction['occurrences']==8
assert first['sources'][mods[1]]['source_text'].count(correction['old_application'])==8
assert first['sources'][mods[1]]['source_text'].replace(correction['old_application'],correction['correct_application'])==base['sources'][mods[1]]['source_text']
assert first['sources'][mods[0]]['source_text']==base['sources'][mods[0]]['source_text']
changed={}
for name in mods:
 before=base['sources'][name]['source_text'];after=sp['sources'][name]['source_text']
 assert skeleton(before)==skeleton(after),name
 changed[name]=[i+1 for i,(a,b)in enumerate(zip(bodies(before),bodies(after)))if a[1]!=b[1]]
 assert changed[name]==([3,4]if name==mods[0]else[])
 assert Path(sp['sources'][name]['path']).read_text()==after and sha(sp['sources'][name]['path'])==sp['sources'][name]['sha256']
 assert sha(sp['sources'][name]['immutable_archive'])==sp['sources'][name]['archive_sha256']==sp['sources'][name]['sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',mask(after))
for key,binding,label in [('final_source_diff',first,'original-v1'),('proof_only_diff',base,'statement-baseline-v2')]:
 diff=''.join(''.join(difflib.unified_diff(binding['sources'][name]['source_text'].splitlines(True),sp['sources'][name]['source_text'].splitlines(True),fromfile=label+'/'+name+'.v',tofile='local-pass/'+name+'.v'))for name in mods)
 assert Path(p[key]).read_text()==diff and sha(p[key])==p[key+'_sha256']
expected_receipt='6186b2b43f71878c2d5dde94e0d5028c54844780c39fb5ecbfc12345848c5c74'
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4432 and not set(mods)&set(c['objects'])
for name,row in p['firstcheck_records'].items():
 assert sha(row['receipt'])==row['receipt_sha256']==expected_receipt;f=load(row['receipt'])
 assert f['helper_exited_and_reaped']and f['passed_modules']==mods and f['helper_exit_code']==row['overall_helper_exit_code']==0
 assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':p['new_objects'][name]['source_sha256'],'.vo':p['new_objects'][name]['object_sha256']}
 assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
receipt_hashes={1:'0ca4a65adae25c06446f8e6557069b70357824506cf95fbf004584c11fc546ee',2:'99909d71926231aa85f3e36b9111ef785268e31f557ab2bb06ee5c05ebc23596',3:expected_receipt}
for attempt in [1,2,3]:
 receipt=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');assert sha(receipt)==receipt_hashes[attempt];f=load(receipt)
 assert f['helper_exited_and_reaped']and f['helper_exit_code']==(0 if attempt==3 else 1)and f['passed_modules']==(mods if attempt==3 else[])
 log=L/(S+f'-firstcheck-attempt{attempt}.log');assert sha(log)==f['log_sha256'];text=log.read_text();assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 for path,h in f.get('source_snapshots',{}).items():assert sha(path)==h
 if attempt>1:
  assert f['continuation_helper_sha256']==sp['continuation_helper_sha256']and f['continuation_proposal_sha256']==sp['continuation_proposal_sha256']
  for prior,row in f['prior_attempts'].items():
   expected=L/(S+f'-firstcheck-attempt{prior}-checkpoint.json');assert row['receipt']==str(expected)and sha(expected)==row['receipt_sha256']
for attempt in range(4,7):
 for suffix in ['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+f'-firstcheck-attempt{attempt}'+suffix)).exists()
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);z=R/'rocq'/(name+'.v');assert sha(z)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',z.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert row['sha256']==p['new_objects'][name]['source_sha256'];visit(name)
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
 for provider,pair in sp['accepted_direct_provider_tables'][name].items():
  assert c['objects'][provider]=={k:pair[k]for k in ['source_sha256','object_sha256']}
  assert sha(pair['source_path'])==pair['source_sha256']and sha(pair['object_path'])==pair['object_sha256']
assert len(seen&set(mods))==2 and len(seen&set(c['objects']))==len(seen)-2
for z in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not z.exists(),z
s=H.read_text();assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected='MAIN4432_METADATA_ONLY_PASS:4430 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected and review.stderr==''
result={'status':'main4432_two_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'prior_pairs':4430,'new_pairs':p['new_objects'],'all_pairs':4432,'successful_firstcheck_receipt':expected_receipt,'all_three_attempts_and_source_versions_preserved':True,'attempts4_through6_absent':True,'section_parameter_application_corrections_separate':8,'final_changed_proof_body_numbers':changed,'definitions_statements_imports_identical_to_approved_v2':True,'no_added_premises_or_imports':True,'evidence_files':42,'transitive_source_modules':len(seen),'old_provider_modules':len(seen)-2,'copied_libraries':703,'native_runtime_artifacts':3705,'entire_helper_exact_label_module_baseline_derivative':True,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_identical_to_accepted_previous_audit':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_global_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
