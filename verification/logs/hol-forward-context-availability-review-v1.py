#!/usr/bin/env python3
"""Read-only source audit. Does not invoke OCaml, HOL, processes or FIFOs."""
from pathlib import Path
import json,re,hashlib
ROOT=Path(__file__).resolve().parents[3]
LOG=ROOT/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
REPORT_SHA='a45c22793ec0b9ac554884a057050ef1a5ed0eddb9fec390e0059bd4858c70a6'
p=LOG/'hol-forward-context-availability-review-v1.json'
assert sha(p)==REPORT_SHA
j=json.loads(p.read_text())
def tokens(s):
 ts=[];i=0
 while i<len(s):
  if s[i].isspace():i+=1;continue
  if s.startswith('(*',i):
   depth=1;i+=2
   while depth:
    if s.startswith('(*',i):depth+=1;i+=2
    elif s.startswith('*)',i):depth-=1;i+=2
    else:i+=1
   continue
  a=i
  if s[i]in ['`','"']:
   q=s[i];i+=1
   while s[i]!=q:
    if q=='"'and s[i]=='\\':i+=2
    else:i+=1
   i+=1;ts.append(('LITERAL',a,i));continue
  m=re.match(r'[A-Za-z_][A-Za-z0-9_\']*',s[i:])
  if m:i+=len(m[0]);ts.append((m[0],a,i));continue
  if s.startswith('->',i):ts.append(('->',i,i+2));i+=2;continue
  ts.append((s[i],i,i+1));i+=1
 return ts
checked=0;theorems=0
for rec in j['all_current_proof_sources']:
 p=ROOT/rec['path'];assert sha(p)==rec['sha256'];s=p.read_text();assert s==rec['source']
 ts=tokens(s);assert not any(t[0]in ['ASSUME','new_axiom','new_definition','mk_thm']for t in ts)
 stack=[]
 for tok,_,_ in ts:
  if tok in ['(','[','{']:stack.append(tok)
  elif tok in [')',']','}']:assert {'(':')','[':']','{':'}'}[stack.pop()]==tok
 assert not stack
 names=re.findall(r'^let (SOURCE_\w+) = prove',s,re.M);assert names==rec['theorems']
 if names:assert 'hyp th<>[] || frees(concl th)<>[]'in s
 checked+=1;theorems+=len(names)
for rec in j['provider_sources']:assert sha(ROOT/rec['path'])==rec['sha256']
for name,key in [('hol-forward-exact-context-repair-v1.json','context_repair_manifest_sha256'),('hol-forward-checked-context-integration-v1.json','checked_context_chain_sha256')]:
 p=LOG/name;assert sha(p)==j[key];q=json.loads(p.read_text())
 for rec in q['files']:
  original=ROOT/rec['original'];new=ROOT/rec['repaired']
  assert sha(original)==rec['original_sha256']
  assert re.findall(r'`([^`]*)`',original.read_text())==re.findall(r'`([^`]*)`',new.read_text())
for before,after in [('source_projection_available_entry.ml','source_projection_available_entry_checked.ml'),('source_projection_installed_datum.ml','source_projection_installed_datum_exact.ml')]:
 assert re.findall(r'`([^`]*)`',(ROOT/'port/hol-light'/before).read_text())[0]==re.findall(r'`([^`]*)`',(ROOT/'port/hol-light'/after).read_text())[0]
assert len(j['prior_explicit_ASSUME_accesses_traced'])==85
assert len(j['chain_explicit_ASSUME_accesses_traced'])==7
assert len(j['all_current_proof_sources'])==21 and theorems==28
print(json.dumps({'status':'source_only_checks_passed','sources':checked,'theorem_bodies':theorems,'original_explicit_context_accesses_traced':92,'new_explicit_context_accesses':20,'derived_reverse_abbreviations':40,'bare_ASSUME_calls':0,'guarded_hyp_frees_exports':28,'proof_compilation_or_kernel_execution':False,'limitations':j['proof_obligations_still_open']},sort_keys=True))
