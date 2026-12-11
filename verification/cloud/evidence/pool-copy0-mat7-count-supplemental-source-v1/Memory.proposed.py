class Memory:
 """Authentication of supplied bytes only; makes no physical identity observation."""
 def __init__(self,pins,buffers):
  require(type(pins)is dict and type(buffers)is dict and 0<len(pins)<=16384 and set(pins)==set(buffers),'complete finite supplied map')
  self.pins=dict(pins);self.buffers=dict(buffers);self.files={};self.inputs={};self.total=0
  for p,h in pins.items():
   descriptor({'path':p,'sha256':h});raw=buffers[p]
   require(type(raw)is bytes and len(raw)<=256*2**20,'unchanged per-leaf256MiB cap')
   require(digest(raw)==h,'supplied bytes do not match finite pin: '+p);self.total+=len(raw)
  require(self.total<=2*2**30,'unchanged total2GiB cap')
 def raw(self,value):
  value=descriptor(value);p,h=value['path'],value['sha256']
  require(self.pins.get(p)==h,'required input absent or conflicting: '+p)
  self.files[p]=h;self.inputs[p]=(h,None);return self.buffers[p]
 def bind(self,p,h,retain=True,gate=False):
  raw=self.raw({'path':str(p),'sha256':h});return raw if retain else None
 def read(self,p,h=None):return self.raw({'path':str(p),'sha256':self.pins[str(p)] if h is None else h})
 def file(self,p,h=None):
  h=self.pins[str(p)]if h is None else h;self.read(p,h);return h
 def json(self,p,h=None):return strict_json(self.read(p,h))
 def doc(self,value):return strict_json(self.raw(value))
 def descriptor(self,value):return self.doc(value)
 def map(self,values):
  require(type(values)is dict,'explicit pin map')
  for p,h in values.items():self.raw({'path':p,'sha256':h})
 def lines(self,p):return iter(self.read(p).decode('utf-8').splitlines(keepends=True))
 def add_history(self,history):
  raw=encode(history);h=digest(raw)
  if HISTORY_PATH in self.pins:require(self.pins[HISTORY_PATH]==h and self.buffers[HISTORY_PATH]==raw,'existing history differs from exact construction')
  else:
   require(len(self.pins)<16384 and len(raw)<=256*2**20 and self.total+len(raw)<=2*2**30,'history exceeds unchanged finite limits')
   self.pins[HISTORY_PATH]=h;self.buffers[HISTORY_PATH]=raw;self.total+=len(raw)
  return {'path':HISTORY_PATH,'sha256':h}