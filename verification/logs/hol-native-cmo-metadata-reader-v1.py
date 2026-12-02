from pathlib import Path
import struct,sys,json,hashlib
sys.setrecursionlimit(100000)
class Block:
 def __init__(self,tag):self.tag=tag;self.fields=[]
class Decoder:
 def __init__(self,b):
  magic,n,count,w32,w64=struct.unpack('>IIIII',b[:20]);assert magic==0x8495a6be
  self.b=b[20:20+n];self.p=0;self.ob=[];self.expected=count
 def uint(self,n):r=int.from_bytes(self.b[self.p:self.p+n],'big');self.p+=n;return r
 def read(self):
  c=self.uint(1)
  if c>=0x80:return self.block(c&15,(c>>4)&7)
  if c>=0x40:return c&63
  if c>=0x20:return self.string(c&31)
  if c<=3:
   n=1<<c;x=self.uint(n);return x-(1<<(8*n)) if x>>(8*n-1) else x
  if c in [4,5,6,0x14]:return self.ob[-self.uint({4:1,5:2,6:4,0x14:8}[c])]
  if c in [8,0x13]:x=self.uint(4 if c==8 else 8);return self.block(x&255,x>>10)
  if c in [9,10,0x15]:return self.string(self.uint({9:1,10:4,0x15:8}[c]))
  if c in [11,12]:v=self.b[self.p:self.p+8];self.p+=8;self.ob.append(v);return v
  if c in [13,14,15,7,22,23]:
   n=self.uint({13:1,14:1,15:4,7:4,22:8,23:8}[c]);v=self.b[self.p:self.p+8*n];self.p+=8*n;self.ob.append(v);return v
  if c in [24,25]:
   e=self.b.index(0,self.p);id=self.b[self.p:e];self.p=e+1
   if c==24:self.p+=12
   assert id in [b'_i',b'_j',b'_n'],id
   n={b'_i':4,b'_j':8,b'_n':None}[id]
   if n is None:n={1:4,2:8}[self.uint(1)]
   v=(id,self.b[self.p:self.p+n]);self.p+=n;self.ob.append(v);return v
  raise ValueError((hex(c),self.p))
 def block(self,tag,n):
  o=Block(tag)
  if n:self.ob.append(o)
  for _ in range(n):o.fields.append(self.read())
  return o
 def string(self,n):v=self.b[self.p:self.p+n];self.p+=n;self.ob.append(v);return v
 def decode(self):
  x=self.read();assert self.p==len(self.b),(self.p,len(self.b));assert len(self.ob)==self.expected,(len(self.ob),self.expected);return x

def ls(x):
 out=[]
 while x!=0:
  assert isinstance(x,Block) and x.tag==0 and len(x.fields)==2
  a,x=x.fields;out.append(a)
 return out

def unit(u):
 f=u.fields;assert u.tag==0 and len(f)==10
 get=[];put=[]
 for pair in ls(f[3]):
  rel,pos=pair.fields
  if rel.tag==1:get.append(rel.fields[0].decode())
  if rel.tag==3:put.append(rel.fields[0].decode())
 return dict(name=f[0].decode(),required_initializers=[x.decode() for x in ls(f[5])],relocation_get_compunits=sorted(set(get)),provided_compunits=sorted(set(put)),force_link=bool(f[7]),code_bytes=f[2],debug_bytes=f[9])
