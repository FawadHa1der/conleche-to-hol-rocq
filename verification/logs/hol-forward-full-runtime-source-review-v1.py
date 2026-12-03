#!/usr/bin/env python3
"""Bounded source-only audit; no proof, compiler, process, FIFO or parent action."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[3]
R=ROOT/'port/hol-light';L=ROOT/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
p=L/'hol-forward-full-runtime-source-review-v1.json'
assert sha(p)=='d42381def79948255b366d39b109240cee9309ae7272fbafaabe76e7261d4e0d'
j=json.loads(p.read_text())
def statement(p,b):
 s=p.read_text();a=s.index('let '+b+' = prove');return re.search(r'`([^`]*)`',s[a:])[1]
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

for key in ['preserved_table_packet','preserved_context_packet','downstream_chain']:
 rec=j[key];assert sha(ROOT/rec['path'])==rec['sha256']
texts={}
for rec in j['provider_sources']+j['files']:
 p=ROOT/rec['path'];assert sha(p)==rec['sha256'];texts[p.name]=p.read_text()
def exported(f,seen=None):
 seen=set() if seen is None else seen
 if f in seen:return set()
 seen.add(f);s=texts.get(f,'');out=set(re.findall(r'^let\s+(SOURCE_[A-Z0-9_]+)\b',s,re.M))
 for m in re.findall(r'^include\s+(\w+)\s*;;',s,re.M):out|=exported(m.lower()+'.ml',seen)
 return out
for rec in j['files']:
 p=ROOT/rec['path'];s=p.read_text();assert s==rec['source']
 ts=tokens(s)
 assert not any(t[0] in ['ASSUME','new_axiom','new_definition','mk_thm'] for t in ts)
 assert 'hyp th<>[] || frees(concl th)<>[]' in s
 bindings=re.findall(r'^let\s+(SOURCE_[A-Z0-9_]+) = prove',s,re.M)
 assert bindings==list(rec['theorems'])
 for b in bindings:assert statement(p,b)==rec['theorems'][b]
 opened=re.findall(r'^open\s+(\w+)\s*;;',s,re.M);assert opened==rec['source_open_units']
 available=exported(p.name)
 for m in opened:available|=exported(m.lower()+'.ml')
 for i,(t,_,_) in enumerate(ts):
  if t.startswith('SOURCE_') and not(i and ts[i-1][0]=='.'):assert t in available,(p.name,t)
for rec in j['same_statement_consumers']:
 p=ROOT/rec['original_path'];assert sha(p)==rec['original_sha256']
 assert statement(p,rec['original_binding'])==rec['original_statement']
 assert statement(ROOT/rec['new_path'],rec['new_binding'])==rec['original_statement']
for rec in j['original_provider_clauses']:
 p=ROOT/rec['path'];assert sha(p)==rec['sha256'];s=p.read_text();a=s.index('let '+rec['binding']+' ')
 assert re.search(r'`([^`]*)`',s[a:])[1]==rec['original_hol_statement_or_definition']
chain=json.loads((ROOT/j['downstream_chain']['path']).read_text())
for rec in chain['files']:
 a=ROOT/rec['original'];b=ROOT/rec['new'];assert sha(a)==rec['original_sha256'];assert sha(b)==rec['sha256']
 assert re.findall(r'`([^`]*)`',a.read_text())==re.findall(r'`([^`]*)`',b.read_text())
# Check the sensitive environment distinction in the new certificate theorem.
a=statement(R/'source_container_history_full_runtime_obligations.ml','SOURCE_HISTORY_FULL_NATIVE_DEFINITION_CERTIFICATES')
assert 'source_wfCertAccepted(source_core mode)(source_flattenEnv fe)' in a
assert 'source_checkTypePins(source_core mode)(source_flattenEnv fe)' in a
assert 'source_call_defeq(source_core mode)(source_flattenEnv fe)' in a
assert '(!phi. ALL(source_wfHolds S' in a and '(source_flattenEnv out)phi)' in a
assert 'MEM(cv_name cv)source_natWfNames ==>' in a
assert 'source_callsSound S cval(source_flattenEnv out)' not in a
b=statement(R/'source_container_history_full_runtime_obligations.ml','SOURCE_FULL_QUOTIENT_TYPE_INTERPRETATION')
assert 'kind=QType ==>' in b
print(json.dumps({'status':'source_only_review_passed','sources':len(j['files']),
 'new_theorem_bodies':sum(len(r['theorems']) for r in j['files']),
 'same_statement_consumers':len(j['same_statement_consumers']),
 'unchanged_downstream_sources':len(chain['files']),
 'original_provider_clauses':len(j['original_provider_clauses']),
 'unqualified_SOURCE_provider_gaps':0,'bare_ASSUMEs':0,
 'compiler_or_proof_execution':False},sort_keys=True))
