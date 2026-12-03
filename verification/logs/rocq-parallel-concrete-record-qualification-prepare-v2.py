"""Token-aware source derivative only. Archives failed bytes; never compiles."""
from pathlib import Path
import hashlib,json,re,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-concrete-record'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,v):
 assert not p.exists(),p
 p.write_text(json.dumps(v,indent=2)+'\n' if isinstance(v,dict) else v)
def parts(text):
 """Coq comments nest; double quotes escape inside strings. Identifiers include apostrophes."""
 i=0
 while i<len(text):
  start=i
  if text.startswith('(*',i):
   depth=1;i+=2
   while depth:
    assert i<len(text),'unclosed comment'
    if text.startswith('(*',i):depth+=1;i+=2
    elif text.startswith('*)',i):depth-=1;i+=2
    else:i+=1
   yield 'comment',text[start:i]
  elif text[i]=='"':
   i+=1
   while True:
    assert i<len(text),'unclosed string'
    if text[i]=='"':
     if i+1<len(text) and text[i+1]=='"':i+=2
     else:i+=1;break
    else:i+=1
   yield 'string',text[start:i]
  else:
   m=re.match(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",text[i:])
   if m:i+=len(m[0]);yield 'identifier',m[0]
   else:i+=1;yield 'other',text[start:i]
def qualify(text,mapping):
 out=[];events=[]
 for kind,token in parts(text):
  before=token
  if kind=='identifier' and '.' in token:
   head,tail=token.split('.',1)
   if head in mapping:token=mapping[head]+'.'+tail;events.append({'old':before,'new':token})
  out.append(token)
 return ''.join(out),events
def skeleton(text):return re.sub(r'Proof\..*?Qed\.','Proof. Qed.',text,flags=re.S)
# Lexer boundaries are tested without invoking Rocq or touching runtime state.
tests=[('K.Step','Long.Step'),('Other.K.Step','Other.K.Step'),('Kappa.Step','Kappa.Step'),('(* K.Step (* K.Step *) *) K.Step','(* K.Step (* K.Step *) *) Long.Step'),('"K.Step ""still K.Step""" K.Step','"K.Step ""still K.Step""" Long.Step'),("K.step' K.Step", "Long.step' Long.Step")]
for before,after in tests:assert qualify(before,{'K':'Long'})[0]==after
receipt=L/(S+'-firstcheck-attempt1-checkpoint.json');f=load(receipt)
assert sha(receipt)=='7e7717316b7871b7293d0152dfeadc8f799a9dd93752ce6afdc30bbe19660b3c' and f['helper_exit_code']==1 and f['helper_exited_and_reaped'] and not f['passed_modules']
log=L/(S+'-firstcheck-attempt1.log');assert sha(log)==f['log_sha256']=='ce0bd48fb7922ec3f5e8c7f87e3c4a02172d9d8127429dadced7524b8145dabb'
old=load(L/(S+'-source-proposal-v1.json'));rows={};all_sources={}
repairs={'SourcePromiseConcreteRecordStep':{'apply R.actual;':'eapply R.actual;','apply actual;':'eapply actual;'},'SourcePromiseSelectedRecordInstructions':{'apply C.caller_tick;':'eapply C.caller_tick;','apply C.foreign_tick;':'eapply C.foreign_tick;','apply actual;':'eapply actual;'}}
for name,row in old['sources'].items():
 path=Path(row['path']);original=path.read_text();assert original==row['source_text'] and sha(path)==row['sha256']
 archive=L/(S+'-attempt1-'+name+'.v');save(archive,original)
 mapping=dict(re.findall(r'^Module (\w+):=([A-Za-z_][A-Za-z0-9_\.]*)\.\n',original,re.M));assert len(mapping)==(8 if name.endswith('Step') else 7)
 without=re.sub(r'^Module (\w+):=([A-Za-z_][A-Za-z0-9_\.]*)\.\n','',original,flags=re.M)
 qualified,events=qualify(without,mapping)
 repaired=original;counts={}
 for before,after in repairs[name].items():
  count=repaired.count(before);assert count>0;counts[before]=count;repaired=repaired.replace(before,after)
 assert skeleton(repaired)==skeleton(original)
 final,_=qualify(re.sub(r'^Module (\w+):=([A-Za-z_][A-Za-z0-9_\.]*)\.\n','',repaired,flags=re.M),mapping)
 assert skeleton(final)==skeleton(qualified)
 assert [t for k,t in parts(original) if k in ['comment','string']]==[t for k,t in parts(final) if k in ['comment','string']]
 assert not re.findall(r'^Module (\w+):=',final,re.M)
 for kind,t in parts(final):assert not(kind=='identifier' and '.' in t and t.split('.',1)[0] in mapping),t
 q=L/(S+'-qualification-only-v2-'+name+'.v');save(q,qualified)
 finalarchive=L/(S+'-qualified-repair-v2-'+name+'.v');save(finalarchive,final)
 qdiff=L/(S+'-qualification-v2-'+name+'.diff');save(qdiff,''.join(difflib.unified_diff(original.splitlines(True),qualified.splitlines(True),fromfile='attempt1/'+name+'.v',tofile='qualified-only/'+name+'.v')))
 pdiff=L/(S+'-tactic-v2-'+name+'.diff');save(pdiff,''.join(difflib.unified_diff(qualified.splitlines(True),final.splitlines(True),fromfile='qualified-only/'+name+'.v',tofile='qualified-repair/'+name+'.v')))
 rows[name]={'original':str(archive),'original_sha256':sha(archive),'alias_mapping':mapping,'expanded_qualified_identifiers':events,'qualification_only':str(q),'qualification_only_sha256':sha(q),'final_candidate':str(finalarchive),'final_sha256':sha(finalarchive),'qualification_diff':str(qdiff),'qualification_diff_sha256':sha(qdiff),'tactic_diff':str(pdiff),'tactic_diff_sha256':sha(pdiff),'proof_repairs':counts,'comments_strings_unchanged':True,'definitions_and_theorem_statements_equal_after_alias_expansion':True}
 all_sources[path]=final
inv=load(L/'rocq-native-toolchain-checkpoint.json')['native_artifact_sha256'];primary=[]
for rel,ranges in [('kernel/mod_typing.ml',[(292,301)]),('kernel/modops.ml',[(166,201),(266,294),(360,397)])]:
 path=W/'.proof-native/opam/conleche-native/lib/rocq-runtime'/rel;assert sha(path)==inv[str(path)];lines=path.read_text().splitlines(True)
 primary.append({'path':str(path),'sha256':sha(path),'already_in_exact_native_3705_inventory':True,'excerpts':[{'first_line':a,'last_line':b,'text':''.join(lines[a-1:b])} for a,b in ranges]})
report={'status':'source_only_qualification_and_proof_repair_prepared_no_retry','rows':rows,'failed_receipt':str(receipt),'failed_receipt_sha256':sha(receipt),'failed_log':str(log),'failed_log_sha256':sha(log),'measured_failed_compile':{'seconds':57.11,'peak_rss_kib':7101568,'minimum_system_memory_free_percentage':82,'Module_R_seconds':3.401,'Module_K_seconds':34.912,'Module_F_seconds':8.838,'three_aliases_total_seconds':47.151},'primary_compiler_sources':primary,'source_supported_inference':'Rocq translates module identifier aliases by strengthening/substituting module signatures and registering components recursively. Removing these new alias declarations and qualifying the same referenced identifiers avoids this alias elaboration work. The previous log separately attributes 47.151 seconds to three aliases. No reduction in peak memory or total time has yet been measured for this derivative.','semantic_scope':'All referenced constants in definitions and theorem statements are preserved after lexical alias expansion. Only proof apply→eapply repairs differ otherwise. Local module alias exports are intentionally removed from these never-accepted new modules; no accepted consumer is changed. No claim of byte-identical .vo output.','lexer_boundary_tests':tests,'lexer_boundary_tests_passed':6,'all_guards_unchanged':True,'no_compiler_kernel_or_parent_action':True,'root_review_and_new_slot_required':True}
save(L/(S+'-qualification-repair-v2.json'),report)
# Original failed bytes are durably frozen before changing only these two unaccepted drafts.
for path,text in all_sources.items():path.write_text(text)
print(json.dumps({'report_sha256':sha(L/(S+'-qualification-repair-v2.json')),'final_sources':{n:r['final_sha256'] for n,r in rows.items()},'aliases_removed':{n:len(r['alias_mapping']) for n,r in rows.items()},'proof_repairs':{n:r['proof_repairs'] for n,r in rows.items()}},indent=2))
