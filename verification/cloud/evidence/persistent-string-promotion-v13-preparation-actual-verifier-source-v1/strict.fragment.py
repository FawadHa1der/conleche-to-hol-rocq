def strict(raw):
 def pairs(items):
  out={}
  for k,v in items:
   if k in out:raise ValueError('duplicate key '+k)
   out[k]=v
  return out
 def fail(v):raise ValueError('nonfinite '+v)
 def floating(v):
  f=float(v)
  if not math.isfinite(f):raise ValueError('nonfinite float')
  return f
 return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=fail,parse_float=floating)
def canonical(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def same(a,b):return canonical(a)==canonical(b)
