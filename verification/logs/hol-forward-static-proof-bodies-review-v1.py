#!/usr/bin/env python3
"""Bounded source-text review only. Does not invoke any compiler or HOL process."""
from pathlib import Path
import re,json,hashlib
ROOT=Path(__file__).resolve().parents[2]
ML=ROOT/'hol-light';LOG=ROOT/'verification/logs'
def sha(b):return hashlib.sha256(b).hexdigest()
def quote(s,name):
 a=s.index(' (`',s.index('let '+name+' = prove'))+3;b=s.index('`,\n',a)
 return s[a:b]
def balanced(s):
 # Check OCaml delimiters outside comments, string literals and HOL quotations.
 # This is lexical checking only, not parsing or type/proof checking.
 stack=[];i=0;comment=0;mode=None
 while i<len(s):
  if comment:
   if s.startswith('(*',i):comment+=1;i+=2;continue
   if s.startswith('*)',i):comment-=1;i+=2;continue
   i+=1;continue
  if mode:
   if mode=='"' and s[i]=='\\':i+=2;continue
   if s[i]==mode:mode=None
   i+=1;continue
  if s.startswith('(*',i):comment=1;i+=2;continue
  if s[i] in ('"','`'):mode=s[i];i+=1;continue
  c=s[i]
  if c in '([{':stack.append(c)
  elif c in ')]}':
   assert stack and stack.pop()=={')':'(',']':'[','}':'{'}[c],(i,c)
  i+=1
 assert not stack and not comment and not mode,(stack,comment,mode)
files=[
 ('source_fitted_prior_records_at_roots.ml','SOURCE_LFP_PRIOR_RECORDS_AT_NEW_ROOTS'),
 ('source_fitted_actual_pass_graph_inputs.ml','SOURCE_ACTUAL_PASS_GRAPH_STATIC_INPUTS'),
 ('source_fitted_actual_pass_graph_induction_from_inputs.ml','SOURCE_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS'),
 ('source_projection_accepted_table_entries.ml','SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS'),
 ('source_projection_available_table_types_inputs.ml','SOURCE_AVAILABLE_TABLE_TYPES_FROM_ENTRY_INPUTS'),
 ('source_container_history_actual_graph_kit_from_inputs.ml','SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS')]
entries=[]
for f,n in files:
 b=(ML/f).read_bytes();s=b.decode();balanced(s);statement=quote(s,n)
 assert 'hyp th<>[] || frees(concl th)<>[]' in s
 assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|admit|sorry)\b',s)
 entries.append({'path':'hol-light/'+f,'sha256':sha(b),'theorem':n,'statement_sha256':sha(statement.encode()),'lines':len(s.splitlines()),'source':s,'status':'uncompiled_unsealed','static_opens':re.findall(r'^open (\w+);;',s,re.M),'source_has_hyp_and_frees_export_guard':True,'lexical_delimiters_balanced':True})
originals={
 'source_fitted_actual_pass_graph_induction.ml':'4d2e00ae3d26778a99bca8e0b14a396670e12a3ad4e793525d68b90602f535ab',
 'source_projection_available_entry.ml':'ec608e91dcdad149be9499e27ef5d472001c144784af934bad0b6647ce42c190',
 'source_projection_available_table_types.ml':'11c1d230079343f85793e1e76c6140a966c261b7f3dac22ffc5b95fd1d24137f',
 'source_container_history_actual_graph_kit.ml':'1f1355cfa3a013f4b06a1eeb2bbbe9fa8b67e903ce49acd62554383ccabd0dd3',
 'source_container_history_actual_graph_kit_clauses.ml':'f5d07affde532090faa540332d201c03fc35badf0aa4212ab8fcb7581c8bf9ff'}
for f,h in originals.items():assert sha((ML/f).read_bytes())==h,(f,'original changed')
equalities=[]
for old,on,new,nn in [
 ('source_fitted_actual_pass_graph_induction.ml','SOURCE_ACTUAL_PASS_GRAPH_INDUCTION',files[2][0],files[2][1]),
 ('source_projection_available_table_types.ml','SOURCE_AVAILABLE_STRUCT_PROJ_TABLE_TYPES_NATIVE',files[4][0],files[4][1]),
 ('source_container_history_actual_graph_kit.ml','SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT',files[5][0],files[5][1])]:
 x=quote((ML/old).read_text(),on);y=quote((ML/new).read_text(),nn);assert x==y
 equalities.append({'original':old,'derivative':new,'byte_identical_statement':True,'sha256':sha(x.encode())})
cor=json.loads((LOG/'hol-forward-static-premise-correspondence-v1.json').read_text())
generic=(ML/'source_fitted_actual_graph_induction.ml').read_text()
assert sha(generic.encode())==cor['generic_sha256']
x=quote(generic,'SOURCE_FITTED_ACTUAL_GRAPH_INDUCTION');tail=x[x.index('.')+1:]
parts=[];start=0;depth=0;i=0
while i<len(tail):
 if tail[i]=='(':depth+=1
 elif tail[i]==')':depth-=1
 if depth==0 and tail.startswith('/\\',i):parts.append(tail[start:i].strip());i+=2;start=i;continue
 if depth==0 and tail.startswith('==>',i):parts.append(tail[start:i].strip());break
 i+=1
assert len(parts)==100
mapping=cor['simultaneous_token_substitution'];pattern=re.compile(r'\b('+'|'.join(map(re.escape,mapping))+r')\b')
inst=[pattern.sub(lambda m:mapping[m[0]],x) for x in parts]
assert cor['premises']==[{'index':i+1,'original':x,'instantiated':y} for i,(x,y) in enumerate(zip(parts,inst))]
static=quote((ML/files[1][0]).read_text(),files[1][1]);old=quote((ML/'source_fitted_actual_pass_graph_induction.ml').read_text(),'SOURCE_ACTUAL_PASS_GRAPH_INDUCTION')
assert static[:static.index('    /\\ (!phi baseRho prefix.')]==old[:old.index('    /\\ (!phi baseRho prefix.')]
assert static.endswith('      '+' /\\\n      '.join(inst)+')')
result={'schema':'hol-forward-static-proof-bodies-source-review-v1','status':'source_text_checks_passed_not_compiled_or_kernel_checked','sources':entries,'originals_unchanged':originals,'statement_equalities':equalities,'generic_fifth_law_premises':100,'exact_simultaneous_substitution_checked':True,'same_outer_accepted_pass_contract_and_seven_witnesses':True,'correspondence_sha256':sha((LOG/'hol-forward-static-premise-correspondence-v1.json').read_bytes()),'scope':{'new_axioms':False,'fresh_semantic_callback':False,'compiler_or_proof_run':False,'parents_changed':False,'available_history_entry_draft_reused_unchanged':True},'limitations':['Lexical/source checks do not establish OCaml typing, HOL well-typedness, tactic success or theorem closure.','Concrete static extractor, available entry/table and GraphRecKit compositions remain uncompiled and unsealed.','Existing 56 control-build and separate fresh-three-source admissions are unchanged and held.','Full declaration fold and arbitrary-fuel/cached production joins are not proved by this packet.']}
(LOG/'hol-forward-static-proof-bodies-source-review-v1.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'sources':len(entries),'premises':100,'unchanged_statements':len(equalities),'report_sha256':sha((LOG/'hol-forward-static-proof-bodies-source-review-v1.json').read_bytes())}))
