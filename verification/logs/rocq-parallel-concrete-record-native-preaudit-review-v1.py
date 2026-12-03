"""Read-only source/artifact/monitor admission. Never starts a compiler or kernel."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-concrete-record'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def monitor(s):return next(x for x in ast.walk(ast.parse(s)) if isinstance(x,ast.Try) and x.finalbody and any(isinstance(z,ast.While) for z in x.body))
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
     if i+1<len(s) and s[i+1]=='"':i+=2
     else:i+=1;break
    else:i+=1
  else:i+=1;continue
  for j in range(start,i):
   if s[j]!='\n':out[j]=' '
 return ''.join(out)
def expand(s,mapping):
 code=mask(s);edits=[];events=[]
 for m in re.finditer(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",code):
  t=m[0]
  if '.' in t and t.split('.',1)[0] in mapping:
   head,tail=t.split('.',1);new=mapping[head]+'.'+tail
   edits.append((m.start(),m.end(),new));events.append({'old':t,'new':new})
 for a,b,new in reversed(edits):s=s[:a]+new+s[b:]
 return s,events
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='95d41e5d71bffc16c9234dda2468b1d114bc0c110c1c9a5217b6205dac1e7f9b';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='fd93c4f081cc2a6b316559f740cb83949705a2b8e04c03b259e3bfd413d8dbac'
old=Path(p['predecessor_helper']);assert sha(old)==p['predecessor_helper_sha256']=='e724193abb2d8f9c89fe05573bde5c58ec66eb79fbde78ca45e6299309d50679'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='2acfd3db108afff72fb8bdaf0b2e69efee3dff884a009b8917d721d7479b3b72';op=load(OP)
mods=['SourcePromiseConcreteRecordStep','SourcePromiseSelectedRecordInstructions'];assert p['new_modules']==list(p['new_objects'])==mods
assert H.read_text()==old.read_text().replace(str(OP),str(P)).replace('4428','4430').replace('4426','4428').replace("['SourceParallelSpawnTaskOrder', 'SourceParallelSignalWaitValue']",repr(mods))
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
assert p['module_count']==4430 and p['prior_module_count']==4428
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4';c=load(C)
assert c['module_count']==len(c['objects'])==4428 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required'] and p['final_recursive_audit_required'] and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment'] and p['native_environment']['OCAMLRUNPARAM']=='o=20' and p['actual_free_kib_admission_floor'] is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit'] and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation'] and not p['compiler_or_kernel_launched'] and not p['full_port_complete']
assert len(p['evidence_files'])==49
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='7dae755cb8c41ceb3283a69afce6f086331aef5d01f47b4b4bc45a1a4a536a6e';sp=load(SP)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']
assert p['historical_status_note']==sp['historical_status_note'] and 'independent kernel acceptance is still pending' in p['historical_status_note']
assert sha(sp['root_qualification_review'])==sp['root_qualification_review_sha256']=='717a680f50bd72004ad2022b15c8022b34e7d29f1bee45dfa61549f3b7d3c465'
first=load(sp['original_binding']);qualified=load(sp['qualified_binding']);last=load(sp['selected_annotation_proposal'])
assert sha(sp['original_binding'])==sp['original_binding_sha256']=='568bce151a936f5ea4467bb6b624b4cbe6926ffb16458c2df99f50e736681ad7'
assert sha(sp['qualified_binding'])==sp['qualified_binding_sha256']=='af7a0cc8e37b8df89c65c8ff5cd5652dc67457b3853a52247ad2ebefa1990f54'
assert sha(sp['selected_annotation_proposal'])==sp['selected_annotation_proposal_sha256']=='bf9a2bc0d4818bf2836912bbad92bc289a18d5dd55f2683113baf37f5b7fe7eb'
assert sp['sources']=={mods[0]:qualified['sources'][mods[0]],mods[1]:last['sources'][mods[1]]}
assert sp['accepted_direct_provider_tables']==first['accepted_direct_provider_tables']
Q=L/(S+'-qualification-repair-v2.json');assert sha(Q)=='c82f39d32fe6ac4543aec2439546ea59891d05ed6ef39c9a0f2ac73e6c455059';q=load(Q)
expected_counts={mods[0]:{'apply R.actual;':2,'apply actual;':4},mods[1]:{'apply C.caller_tick;':1,'apply C.foreign_tick;':1,'apply actual;':2}}
counts={}
for name,row in q['rows'].items():
 original=first['sources'][name]['source_text'];assert Path(row['original']).read_text()==original and sha(row['original'])==row['original_sha256']
 declarations=list(re.finditer(r'^Module (\w+):=([A-Za-z_][A-Za-z0-9_\.]*)\.\n',mask(original),re.M))
 mapping={m[1]:m[2]for m in declarations};assert mapping==row['alias_mapping'];bare=original
 for m in reversed(declarations):bare=bare[:m.start()]+bare[m.end():]
 expanded,events=expand(bare,mapping);assert events==row['expanded_qualified_identifiers'] and expanded==Path(row['qualification_only']).read_text()
 proof_ranges=[m.span()for m in re.finditer(r'\bProof\..*?\bQed\.',mask(expanded),re.S)];edits=[]
 for pattern,count in expected_counts[name].items():
  target=expand(pattern,mapping)[0];matches=list(re.finditer(re.escape(target),mask(expanded)));assert len(matches)==count
  for m in matches:assert any(a<=m.start()<m.end()<=b for a,b in proof_ranges);edits.append(m.start())
 repaired=expanded
 for at in sorted(edits,reverse=True):repaired=repaired[:at]+'e'+repaired[at:]
 assert repaired==Path(row['final_candidate']).read_text()==qualified['sources'][name]['source_text']
 assert sha(row['final_candidate'])==row['final_sha256']
 strip=lambda x:re.sub(r'\bProof\..*?\bQed\.','Proof. Qed.',x,flags=re.S)
 assert strip(repaired)==strip(expanded)
 if name==mods[1]:
  assert (L/(S+'-attempt2-'+name+'.v')).read_text()==repaired
  before='Definition put controls actor phase:=';after='Definition put(controls:nat->PC)(actor:nat)(phase:PC):='
  assert repaired.count(before)==1;repaired=repaired.replace(before,after)
 assert repaired==sp['sources'][name]['source_text']==(R/'rocq'/(name+'.v')).read_text();counts[name]=len(events)
for before,after in q['lexer_boundary_tests']:assert expand(before,{'K':'Long'})[0]==after
inv=load(R/p['native_provenance'])['native_artifact_sha256']
for src in q['primary_compiler_sources']:
 assert sha(src['path'])==src['sha256']==inv[src['path']]
 lines=Path(src['path']).read_text().splitlines(True)
 for e in src['excerpts']:assert ''.join(lines[e['first_line']-1:e['last_line']])==e['text']
expected_receipts={mods[0]:'72d287dd633ed4b0c937bb80827b7169215daa8d7d9597c65383c1d31fd7159a',mods[1]:'3e3cb5c790f5e98971f6536326a7d3e5c64064689eaca7b59e469a792407aae4'}
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4430 and not set(mods)&set(c['objects'])
for name,row in p['firstcheck_records'].items():
 assert sha(row['receipt'])==row['receipt_sha256']==expected_receipts[name];f=load(row['receipt'])
 assert f['helper_exited_and_reaped'] and f['passed_modules']==[name] and f['helper_exit_code']==row['overall_helper_exit_code']==(1 if name==mods[0]else 0)
 assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':p['new_objects'][name]['source_sha256'],'.vo':p['new_objects'][name]['object_sha256']}
 assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped'] and f['helper_exit_code']==(0 if attempt==3 else 1)
 text=(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text();assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 if attempt==1:assert f['passed_modules']==[]
 if attempt==3:assert f['retained_local_pairs_verified'][mods[0]]==p['new_objects'][mods[0]]
finaldiff=''.join(''.join(difflib.unified_diff(first['sources'][name]['source_text'].splitlines(True),sp['sources'][name]['source_text'].splitlines(True),fromfile='original-v1/'+name+'.v',tofile='local-pass/'+name+'.v'))for name in mods)
assert Path(p['final_source_diff']).read_text()==finaldiff and sha(p['final_source_diff'])==p['final_source_diff_sha256']
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);z=R/'rocq'/(name+'.v');assert sha(z)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',z.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text'] and row['sha256']==p['new_objects'][name]['source_sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',mask(row['source_text']));visit(name)
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
 for provider,pair in sp['accepted_direct_provider_tables'][name].items():
  assert c['objects'][provider]=={k:pair[k]for k in ['source_sha256','object_sha256']}
  assert sha(pair['source_path'])==pair['source_sha256'] and sha(pair['object_path'])==pair['object_sha256']
assert len(seen)==1356 and len(seen&set(c['objects']))==1354
for z in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not z.exists(),z
s=H.read_text();assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected='MAIN4430_METADATA_ONLY_PASS:4428 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected and review.stderr==''
result={'status':'main4430_two_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'root_qualification_review_sha256':sha(sp['root_qualification_review']),'prior_pairs':4428,'new_pairs':p['new_objects'],'all_pairs':4430,'firstcheck_receipts':expected_receipts,'passed_Concrete_reused_without_rebuild':True,'all_three_attempts_and_source_versions_preserved':True,'qualified_token_occurrences':counts,'all15_aliases_expanded_10_proof_repairs_and_one_put_annotation_checked_separately':True,'no_added_premises_or_imports':True,'evidence_files':49,'transitive_source_modules':1356,'old_provider_modules':1354,'copied_libraries':703,'native_runtime_artifacts':3705,'entire_helper_exact_label_module_baseline_derivative':True,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_identical_to_accepted_previous_audit':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_global_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
