"""Bounded metadata selection only. Never run the boundary builder or a proof job."""
import hashlib,json,re
from pathlib import Path
HERE=Path(__file__).resolve().parent
OUT=HERE/'attempt01';STATE=OUT/'selection-state.json'
ROOT='/workspace/conleche-to-hol-rocq';C=ROOT+'/verification/cloud';E=C+'/evidence'
CAP=64*2**20
state=json.loads(STATE.read_bytes())if STATE.exists()else{'pins':{},'sizes':{},'reads':{},'deferred':{},'unresolved':[]}
def encode(v):return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def declare(path,sha,why,size=None):
 path=str(path);assert path.startswith('/')and str(Path(path))==path and '..'not in Path(path).parts
 assert re.fullmatch('[0-9a-f]{64}',sha)
 if path in state['pins']:assert state['pins'][path]['sha256']==sha,('conflicting declared pin',path)
 else:state['pins'][path]={'sha256':sha,'reasons':[]}
 if why not in state['pins'][path]['reasons']:state['pins'][path]['reasons'].append(why)
 if size is not None:
  assert type(size)is int and size>=0
  if path in state['sizes']:assert state['sizes'][path]['bytes']==size,('size declaration conflict',path)
  else:state['sizes'][path]={'bytes':size,'basis':why}
 return {'path':path,'sha256':sha}
def addmap(values,why):
 assert type(values)is dict
 for p,h in values.items():declare(p,h,why)
def payload(path):
 p=Path(path)
 return (path.startswith('/opt/') or '.tar.'in p.name or '.part-'in p.name or
  p.suffix in ('.gz','.xz','.zst','.zip','.tgz','.vo','.vos','.vok','.glob','.v','.ml','.mli','.cmo','.cmi','.cmx','.cmxa','.cma','.cmxs','.o','.a','.so','.exe','.dll','.lean','.c','.h','.s','.S') or
  (p.suffix=='.bin'and p.name not in ('runner-combined-output.bin','outer-combined-output.bin')))
def read(path,sha=None,why='explicit selected metadata'):
 path=str(path)
 if sha is not None:declare(path,sha,why)
 sha=state['pins'][path]['sha256']
 if payload(path):
  state['deferred'][path]={'sha256':sha,'reason':'payload/binary/build artifact intentionally unopened'};return None
 if path in state['reads']:
  raw=(OUT/'metadata-cache'/sha).read_bytes();assert hashlib.sha256(raw).hexdigest()==sha;return raw
 size=Path(path).stat().st_size
 if size>CAP:
  state['deferred'][path]={'sha256':sha,'reason':'metadata exceeds64MiB; size observed before byte access','bytes':size}
  return None
 with Path(path).open('rb')as stream:raw=stream.read(CAP)
 assert len(raw)==size,'metadata size changed during bounded read'
 assert hashlib.sha256(raw).hexdigest()==sha,('metadata SHA mismatch',path)
 cache=OUT/'metadata-cache'/sha
 if not cache.exists():
  with cache.open('xb')as stream:stream.write(raw)
 state['reads'][path]={'sha256':sha,'bytes':len(raw),'cache':str(cache),'proof_or_boundary_validation':False}
 declare(path,sha,why,len(raw));return raw
def doc(path,sha=None,why='explicit selected JSON metadata'):
 raw=read(path,sha,why);return None if raw is None else json.loads(raw)
def save():STATE.write_bytes(encode(state))
