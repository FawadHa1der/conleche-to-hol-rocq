"""Read-only check of archived native_export_term-v1 structural ledgers.
No HOL kernel, compiler, queue, parent command, or proof reconstruction occurs.
HOL term frees: Var -> itself; Const -> empty; Comb -> union;
Abs(Var(name,type),body) -> frees(body) minus exact typed binder.
"""
from pathlib import Path
import argparse,hashlib,json,sys
sys.setrecursionlimit(10000)
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
class Decoder:
 def __init__(self,b):self.b=b;self.i=0
 def token(self,b):
  assert self.b[self.i:self.i+len(b)]==b,(self.i,b)
  self.i+=len(b)
 def atom(self):
  start=self.i
  while self.i<len(self.b)and 48<=self.b[self.i]<=57:self.i+=1
  assert self.i>start
  raw=self.b[start:self.i];assert raw==str(int(raw)).encode()
  n=int(raw);self.token(b':');end=self.i+n;assert end<=len(self.b)
  value=self.b[self.i:end];self.i=end;return value
 def ty(self):
  start=self.i;tag=self.b[self.i:self.i+1];self.i+=1
  if tag==b'v':self.atom()
  elif tag==b't':
   self.atom();self.token(b'[')
   while self.b[self.i:self.i+1]!=b']':self.ty()
   self.token(b']')
  else:raise ValueError(('type tag',tag,self.i))
  return self.b[start:self.i]
 def term(self):
  tag=self.b[self.i:self.i+1];self.i+=1
  if tag in (b'v',b'c'):
   key=(self.atom(),self.ty())
   return (tag,key,{key}if tag==b'v'else set())
  assert tag in (b'a',b'l'),('term tag',tag,self.i)
  self.token(b'(');left=self.term();self.token(b')(');right=self.term();self.token(b')')
  if tag==b'a':return(tag,None,left[2]|right[2])
  assert left[0]==b'v','abstraction binder must be variable'
  return(tag,None,right[2]-{left[1]})
def frees(b):
 d=Decoder(b);result=d.term()[2];assert d.i==len(b),('trailing bytes',d.i,len(b));return result
# Distinguish typed identity and byte-framed atoms, with rejection cases.
x=b'v1:xt4:bool[]';y=b'v1:yt4:bool[]';xn=b'v1:xt3:num[]';c=b'c1:Tt4:bool[]';kx=(b'x',b't4:bool[]');ky=(b'y',b't4:bool[]');kxn=(b'x',b't3:num[]')
cases=[(x,{kx}),(c,set()),(b'l('+x+b')('+x+b')',set()),(b'l('+x+b')('+xn+b')',{kxn}),(b'a('+x+b')('+y+b')',{kx,ky}),(b'l('+x+b')(l('+y+b')(a('+x+b')('+y+b')))',set()),(b'l('+x+b')(l('+x+b')('+x+b'))',set()),(b'v3:):xt4:bool[]',{(b'):x',b't4:bool[]')})]
for raw,expected in cases:assert frees(raw)==expected
rejects=[x+b'junk',b'l('+c+b')('+x+b')',b'v2:xt4:bool[]']
for raw in rejects:
 try:frees(raw)
 except (AssertionError,ValueError,IndexError):pass
 else:raise AssertionError('malformed input accepted')
serializer=L/'hol-native-foundation-export-audit-v1.ml';inputs={str(serializer):sha(serializer)};assert sha(serializer)=='380a49789911c76f99a337f5e5da4264ec67cc7918345f89f7889162059c69ea';cohorts=[];all_free=[]
for name,count in [('table21',122)]:
 p=L/f'hol-native-{name}-export-ledger-v1.json';inputs[str(p)]=sha(p);assert sha(p)=='5a284d3853e66628584236f110152c09a1c4c9232fba6f1e866b10adfbeb3563';data=json.loads(p.read_text());assert len(data)==count
 exports=[]
 for x in data:
  assert x['hypotheses']==[]
  if name=='foundation17':assert x['conclusion_encoding']=='native_export_term-v1; length-delimited HOL type/term constructors'
  else:assert x['encoding']=='native_export_term-v1'
  raw=bytes.fromhex(x['conclusion_hex']);assert hashlib.sha256(raw).hexdigest()==x['conclusion_sha256'];free=frees(raw)
  keys=[{'name_hex':n.hex(),'type_encoding_hex':t.hex()}for n,t in sorted(free)]
  exports.append({'name':x['name'],'conclusion_sha256':x['conclusion_sha256'],'free_variables':keys})
  if keys:all_free.append({'cohort':name,**exports[-1]})
 cohorts.append({'cohort':name,'exports':exports,'count':count,'all_hypotheses_empty':True,'all_conclusion_free_variables_empty':all(not z['free_variables']for z in exports)})
out={'status':'all_archived_native_conclusions_have_empty_free_variables'if not all_free else'free_variables_found_no_closure_acceptance','source_serializer':str(serializer),'source_serializer_sha256':sha(serializer),'decoder':str(Path(__file__).resolve()),'decoder_sha256':sha(__file__),'inputs':inputs,'pure_decoder_regression_cases':len(cases)+len(rejects),'export_count':sum(x['count']for x in cohorts),'cohorts':cohorts,'nonclosed_exports':all_free,'scope':'Independent parsing of exact already-recorded structural conclusion bytes plus their receipt-ledger hashes. No historical encoded-conclusion equality claim, no new HOL theorem, no live-state mutation, no new accepted replay. Complements empty-hypothesis checks; future native auditors should check frees directly.'}
ap=argparse.ArgumentParser();ap.add_argument('--output',default=str(L/'hol-native-table21-export-free-variable-review-v1.json'));args=ap.parse_args();p=Path(args.output);assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'exports':out['export_count'],'nonclosed':len(all_free),'report':str(p),'sha256':sha(p)}))
