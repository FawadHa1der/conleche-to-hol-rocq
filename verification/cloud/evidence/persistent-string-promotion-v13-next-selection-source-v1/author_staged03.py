"""Add a non-expanding declared audit-map consistency ledger to pure draft02."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();raw=(O/'build.draft02.py').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='d7443e0ce3189d297b2e8f496cbd61333860052f5c9d1672c2f8ba80a5c96a16'
s=raw.decode()
def replace(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
replace('self.buffers=buffers;self.checked={}','self.buffers=buffers;self.checked={};self.declared={}')
replace("need(p not in self.checked or self.checked[p]==h,'metadata conflict');self.checked[p]=h;return b","need(p not in self.checked or self.checked[p]==h,'metadata conflict');need(p not in self.declared or self.declared[p]==h,'read conflicts with declared clearance pin');self.checked[p]=h;return b")
replace(' def doc(self,value):return strict(self.raw(value))',""" def doc(self,value):return strict(self.raw(value))
 def claim(self,p,h):
  # Declared review-map pins are not metadata reads and never expand S_C.
  selected_pin(p,h);need(p not in self.declared or self.declared[p]==h,'conflicting declared clearance pins');need(p not in self.checked or self.checked[p]==h,'declaration conflicts with authenticated metadata');self.declared[p]=h""")
replace("if p==other:need(record is root and h==ph,'only root may retain exact peer pin')","if p==other:need(record is root and h==ph,'only root may retain exact peer pin')\n   m.claim(p,h)")
ast.parse(s)
with(O/'build.draft03.py').open('xb')as f:f.write(s.encode())
print({'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode()),'source_only':True,'actual_target_writes':False})
