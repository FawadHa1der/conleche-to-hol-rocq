#!/usr/bin/env python3
"""Bounded read-only source review: no compiler, HOL, process or FIFO action."""
from pathlib import Path
import json,re,hashlib
ROOT=Path(__file__).resolve().parents[3]
R=ROOT/'port/hol-light';L=ROOT/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
canon=lambda t:re.sub(r'\s+','',t)
p=L/'hol-forward-table-invariant-source-review-v1.json'
assert sha(p)=='82b44627177508ba80870a10fbec8058ad2f8428194fa099c7c9286959f39543'
j=json.loads(p.read_text())
def statement(file,name):
 s=(R/file).read_text();a=s.index('let '+name+' = prove');return re.search(r'`([^`]*)`',s[a:])[1]

def split(s,op):
 d=0;a=0;out=[];i=0
 while i<len(s):
  if s[i]in '([':d+=1
  elif s[i]in ')]':d-=1
  if d==0 and s.startswith(op,i):out.append(s[a:i]);i+=len(op);a=i;continue
  i+=1
 out.append(s[a:]);return out

def ants(s):return {canon(t)for t in split(split(s.split('.',1)[1],'==>')[0],'/\\')}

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
for rec in j['files']:
 p=ROOT/rec['path'];assert sha(p)==rec['sha256'];s=p.read_text();assert s==rec['source']
 assert not any(t[0]in ['ASSUME','new_axiom','new_definition','mk_thm']for t in tokens(s))
 assert 'hyp th<>[] || frees(concl th)<>[]'in s
for rec in j['provider_sources']:assert sha(ROOT/rec['path'])==rec['sha256']
for key in ['preserved_context_packet','preserved_chain','downstream_chain']:
 rec=j[key];assert sha(ROOT/rec['path'])==rec['sha256']
for rec in j['antecedent_union_comparisons']:
 a=ants(statement(Path(rec['type_provider']['path']).name,rec['type_provider']['binding']))
 b=ants(re.sub(r'\br\b','(source_core mode)',statement(Path(rec['field_provider']['path']).name,rec['field_provider']['binding'])))
 c=ants(statement('source_projection_available_table_invariant.ml',rec['joint_theorem']))
 derived={x for x in a|b if x.startswith('source_lookupGrowth')}
 assert c==(a|b)-derived
 assert sorted(c)==rec['joint_antecedents']==rec['expected_antecedents']
 assert sorted(derived)==rec['derived_instead_of_assumed'] and not rec['extra_callback_or_scope_premises']
rec=j['same_statement_history_consumer'];assert sha(ROOT/rec['original'])==rec['original_sha256']
assert re.findall(r'`([^`]*)`',(ROOT/rec['original']).read_text())[0]==re.findall(r'`([^`]*)`',(ROOT/rec['new']).read_text())[0]
chain=json.loads((ROOT/j['downstream_chain']['path']).read_text())
for rec in chain['files']:
 assert sha(ROOT/rec['original'])==rec['original_sha256'];assert sha(ROOT/rec['new'])==rec['sha256']
 assert re.findall(r'`([^`]*)`',(ROOT/rec['original']).read_text())==re.findall(r'`([^`]*)`',(ROOT/rec['new']).read_text())
for rec in j['fresh_compile_provider_requirements']:assert sha(R/rec['source'])==rec['source_sha256']
print(json.dumps({'status':'source_only_review_passed','sources':len(j['files']),'theorem_bodies':sum(len(r['theorems'])for r in j['files']),'joint_antecedents':[len(r['joint_antecedents'])for r in j['antecedent_union_comparisons']],'invariant_components':len(j['invariant_components']),'added_callback_or_scope_premises':0,'compiler_or_proof_execution':False,'future_direct_provider_requirements':j['fresh_compile_provider_requirements']},sort_keys=True))
