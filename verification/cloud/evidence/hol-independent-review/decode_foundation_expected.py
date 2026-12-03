"""Independent structural decoding/type/free-variable review; no HOL execution."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[4]
LEDGER=ROOT/'verification/logs/hol-native-foundation17-export-ledger-v1.json'
EXPECTED='12c85905d1bc4758c409354df10acb7c301f688da595ad69b26d165bba2ea207'
assert hashlib.sha256(LEDGER.read_bytes()).hexdigest()==EXPECTED
class Decoder:
 def __init__(self,text):self.text=text;self.i=0
 def char(self):
  x=self.text[self.i];self.i+=1;return x
 def require(self,c):assert self.char()==c
 def atom(self):
  start=self.i
  while self.text[self.i].isdigit():self.i+=1
  n=int(self.text[start:self.i]);self.require(':')
  out=self.text[self.i:self.i+n];assert len(out)==n;self.i+=n;return out
 def ty(self):
  k=self.char();name=self.atom()
  if k=='v':return ('var',name)
  assert k=='t';self.require('[');args=[]
  while self.text[self.i]!=']':args.append(self.ty())
  self.require(']');return ('con',name,tuple(args))
 def term(self):
  k=self.char()
  if k in ('v','c'):
   name=self.atom();ty=self.ty();return (ty,{(name,ty)} if k=='v' else set(),(name,ty) if k=='v' else None)
  assert k in ('a','l');self.require('(');left=self.term();self.require(')');self.require('(');right=self.term();self.require(')')
  if k=='a':
   assert left[0][0:2]==('con','fun') and len(left[0][2])==2
   domain,result=left[0][2];assert domain==right[0]
   return result,left[1]|right[1],None
  assert left[2] is not None
  return ('con','fun',(left[0],right[0])),right[1]-{left[2]},None
rows=json.loads(LEDGER.read_text());seen=set()
for row in rows:
 assert row['name'] not in seen;seen.add(row['name'])
 text=bytes.fromhex(row['conclusion_hex']).decode('ascii');d=Decoder(text);ty,free,_=d.term()
 assert d.i==len(text),(row['name'],'trailing encoding')
 assert ty==('con','bool',()),(row['name'],'not proposition')
 assert not free,(row['name'],'free term variables',free)
result={'historical_ledger_sha256':EXPECTED,'export_count':len(rows),'all_names_unique':True,'all_encodings_fully_decoded':True,'all_applications_well_typed':True,'all_conclusions_bool':True,'all_conclusions_term_closed':True,'scope':'Independent expected-conclusion grammar/type/free-variable check only; no kernel proof execution','proof_acceptance':False,'full_port_complete':False}
assert len(rows)==416
print(json.dumps(result,indent=2))
Path(__file__).with_name('decoded-foundation-expected.json').write_text(json.dumps(result,indent=2)+'\n')
