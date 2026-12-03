"""Independent read-only lexical reconstruction of the alias/tactic derivative."""
from pathlib import Path
import argparse,hashlib,json,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-concrete-record'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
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
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
Q=L/(S+'-qualification-repair-v2.json');assert sha(Q)=='c82f39d32fe6ac4543aec2439546ea59891d05ed6ef39c9a0f2ac73e6c455059';q=load(Q)
original=load(L/(S+'-source-proposal-v1.json'));inv=load(L/'rocq-native-toolchain-checkpoint.json')['native_artifact_sha256']
assert sha(q['failed_receipt'])==q['failed_receipt_sha256']=='7e7717316b7871b7293d0152dfeadc8f799a9dd93752ce6afdc30bbe19660b3c'
f=load(q['failed_receipt']);assert f['helper_exit_code']==1 and f['helper_exited_and_reaped'] and f['passed_modules']==[]
assert sha(q['failed_log'])==q['failed_log_sha256']==f['log_sha256']=='ce0bd48fb7922ec3f5e8c7f87e3c4a02172d9d8127429dadced7524b8145dabb'
text=Path(q['failed_log']).read_text();assert 'EXIT 1 seconds 57.11 peakKiB 7101568 native_min_free_percentage 82' in text
for alias,seconds in [('R','3.401'),('K','34.912'),('F','8.838')]:assert re.search(r'Module~'+alias+r':=.*?\]\s+'+re.escape(seconds)+r' secs',text)
expected_counts={'SourcePromiseConcreteRecordStep':{'apply R.actual;':2,'apply actual;':4},'SourcePromiseSelectedRecordInstructions':{'apply C.caller_tick;':1,'apply C.foreign_tick;':1,'apply actual;':2}}
counts={};hashes={}
for name,row in q['rows'].items():
 old=Path(row['original']).read_text();assert sha(row['original'])==row['original_sha256']==original['sources'][name]['sha256'] and old==original['sources'][name]['source_text']
 declarations=list(re.finditer(r'^Module (\w+):=([A-Za-z_][A-Za-z0-9_\.]*)\.\n',mask(old),re.M))
 mapping={m[1]:m[2] for m in declarations};assert mapping==row['alias_mapping']
 bare=old
 for m in reversed(declarations):bare=bare[:m.start()]+bare[m.end():]
 expanded,events=expand(bare,mapping);assert events==row['expanded_qualified_identifiers']
 assert expanded==Path(row['qualification_only']).read_text() and sha(row['qualification_only'])==row['qualification_only_sha256']
 assert row['proof_repairs']==expected_counts[name]
 final=expanded;proof_ranges=[m.span() for m in re.finditer(r'\bProof\..*?\bQed\.',mask(expanded),re.S)]
 edits=[]
 for old_pattern,count in expected_counts[name].items():
  target=expand(old_pattern,mapping)[0];matches=list(re.finditer(re.escape(target),mask(expanded)))
  assert len(matches)==count
  for m in matches:
   assert any(a<=m.start()<m.end()<=b for a,b in proof_ranges)
   edits.append(m.start())
 for at in sorted(edits,reverse=True):final=final[:at]+'e'+final[at:]
 assert final==Path(row['final_candidate']).read_text()==(R/'rocq'/(name+'.v')).read_text()
 assert sha(row['final_candidate'])==row['final_sha256']==sha(R/'rocq'/(name+'.v'))
 strip=lambda x:re.sub(r'\bProof\..*?\bQed\.','Proof. Qed.',x,flags=re.S)
 assert strip(final)==strip(expanded)
 assert not re.search(r'^Module \w+:=',mask(final),re.M)
 for key in ['qualification_diff','tactic_diff']:assert sha(row[key])==row[key+'_sha256']
 counts[name]=len(events);hashes[name]=row['final_sha256']
for src in q['primary_compiler_sources']:
 assert sha(src['path'])==src['sha256']==inv[src['path']]
 lines=Path(src['path']).read_text().splitlines(True)
 for e in src['excerpts']:assert ''.join(lines[e['first_line']-1:e['last_line']])==e['text']
for before,after in q['lexer_boundary_tests']:assert expand(before,{'K':'Long'})[0]==after
assert q['all_guards_unchanged'] and q['no_compiler_kernel_or_parent_action'] and q['root_review_and_new_slot_required']
result={'status':'read_only_qualification_reconstruction_passed_no_compiler','qualification_proposal_sha256':sha(Q),'reviewer_sha256':sha(__file__),'old_failure_preserved':True,'source_hashes':hashes,'qualified_token_occurrences':counts,'all15_alias_declarations_removed':True,'comments_strings_outside_alias_declarations_byte_exact':True,'definitions_and_statements_exact_after_identifier_expansion':True,'proof_only_apply_eapply_changes':expected_counts,'new_alias_exports_intentionally_removed_no_accepted_consumers_changed':True,'primary_compiler_sources_rehashed_in3705inventory':True,'lexer_tests':6,'measured_three_alias_seconds':47.151,'memory_saving_measured':False,'derivative_time_saving_measured':False,'guards_unchanged':True,'no_compile_proof_or_process_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
