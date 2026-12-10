"""Source-only partial builder checks while the decoder interface is being frozen.

No complete actual binding or boundary is validated. These tests cover source
extraction, finite supplied-memory contracts and exact archive-byte representation.
"""
import argparse
import ast
import builtins
import hashlib
import io
import json
import math
import os
from pathlib import Path
import socket
import subprocess

HERE=Path(__file__).resolve().parent
source=(HERE/'materialize_boundary.py').read_bytes()
B={'__name__':'_boundary_source_only'};exec(compile(source,str(HERE/'materialize_boundary.py'),'exec'),B)
source_buffers={p:Path(p).read_bytes() for p,h in B['SOURCES'].values()}
for p,h in B['SOURCES'].values():assert hashlib.sha256(source_buffers[p]).hexdigest()==h,p
source_pins={p:hashlib.sha256(raw).hexdigest() for p,raw in source_buffers.items()}
source_pins[str(HERE/'materialize_boundary.py')]=hashlib.sha256(source).hexdigest()
cases=[]
def yes(name,f):f();cases.append({'name':name,'expected':'pass','passed':True})
def no(name,f):
 try:f()
 except (ValueError,TypeError,KeyError):cases.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
def check(v):
 if not v:raise AssertionError('source fixture assertion')
def hashes(bufs):return {p:hashlib.sha256(b).hexdigest()for p,b in bufs.items()}
def path(name):return B['E']+'/FICTIONAL_BOUNDARY_BYTES/'+name
def descriptor(p,raw):return {'path':p,'sha256':hashlib.sha256(raw).hexdigest()}
def fixture(raw=b'fictional whole',parts=False):
 whole={**descriptor(path('whole.tar.gz'),raw),'bytes':len(raw)}
 manifest={'archive':whole,'proof_acceptance':False,'full_port_complete':False}
 manifest_raw=B['encode'](manifest);mr=descriptor(path('archive-manifest.json'),manifest_raw)
 values={mr['path']:manifest_raw};ps=[]
 if parts:
  for n,start in enumerate(range(0,len(raw),48*2**20)):
   data=raw[start:start+48*2**20];p=path('part-%03d'%n);ps.append({**descriptor(p,data),'bytes':len(data)});values[p]=data
 else:values[whole['path']]=raw
 m=B['Memory'](hashes(values),values)
 binding={'preservation_manifest':mr,'archive_representation':{'mode':'parts'if parts else'whole','whole':whole,'parts':ps}}
 return binding,m

def checks():
 memory=B['Memory'](hashes(source_buffers),source_buffers)
 mods=B['modules'](memory)
 yes('exact four pinned validator modules load from supplied bytes',lambda:check(set(mods)=={'post','peer','capture','recovery'}))
 legacy,guard=B['retained_pure_functions'](memory,mods['post'])
 yes('fixed predecessor and recipe functions extracted',lambda:check(all(k in legacy for k in ('predecessors','verify_recipe','collected_pair'))))
 yes('fixed V8 preimport closure checker extracted',lambda:check('v7_bind_base_source_closure'in guard))
 yes('no live scan/resource/dispatch function in pure subsets',lambda:check(all(k not in legacy and k not in guard for k in ('main','main_v7','scan_groups','memory_sample','runtime_guard','preflight','preflight_v7'))))
 for value in ('{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":1e999}','{"x":-1e999}'):
  no('strict JSON '+value,lambda value=value:B['strict_json'](value.encode()))
 yes('strict JSON finite float accepted',lambda:check(B['strict_json'](b'{"x":1.5}')=={'x':1.5}))
 for p in ('relative','/','/x/../y','/x//y','/x/./y','/outside','/x\\y',B['ROOT']+'/.env\x00'):
  no('descriptor domain '+repr(p),lambda p=p:B['descriptor']({'path':p,'sha256':'a'*64}))
 no('selected interpreter wrong hash',lambda:B['descriptor']({'path':B['PYTHON'],'sha256':'b'*64}))
 yes('selected interpreter exact literal accepted',lambda:B['descriptor']({'path':B['PYTHON'],'sha256':B['PYTHON_SHA']}))
 for bad in ({},False,[],'pins'):
  no('finite pins primitive '+repr(bad),lambda bad=bad:B['Memory'](bad,{}))
 no('memory extra unpinned bytes',lambda:B['Memory']({path('x'):'a'*64},{path('x'):b'x',path('extra'):b'other'}))
 no('memory bytes hash mismatch',lambda:B['Memory']({path('x'):'a'*64},{path('x'):b'x'}))
 no('memory byte type required',lambda:B['Memory']({path('x'):hashlib.sha256(b'x').hexdigest()},{path('x'):'x'}))
 many={path(str(n)):b'x'for n in range(8193)}
 no('finite map count8193 refused',lambda:B['Memory'](hashes(many),many))
 binding,m=fixture();yes('whole bytes identity and length checked',lambda:check(B['archive_bytes'](binding,m)['archive_decoded']is False))
 binding,m=fixture(parts=True);yes('single short part concatenates exact whole',lambda:B['archive_bytes'](binding,m))
 raw=b'a'*(48*2**20)+b'end';binding,m=fixture(raw,True)
 yes('exact48MiB plus short final part',lambda:B['archive_bytes'](binding,m))
 binding['archive_representation']['parts'].reverse()
 no('reordered parts refuse',lambda:B['archive_bytes'](binding,m))
 del raw,binding,m
 raw=b'a'*(48*2**20);binding,m=fixture(raw,True)
 yes('exact chunk multiple has no zero tail',lambda:check(len(binding['archive_representation']['parts'])==1 and B['archive_bytes'](binding,m)['mode']=='parts'))
 binding['archive_representation']['parts'].append({'path':path('zero-tail'),'sha256':hashlib.sha256(b'').hexdigest(),'bytes':0})
 no('zero tail refuses',lambda:B['archive_bytes'](binding,m))
 del raw,binding,m
 for name,mut in [
  ('unknown mode',lambda b,m:b['archive_representation'].update(mode='virtual-whole')),
  ('empty parts',lambda b,m:b['archive_representation'].update(parts=[])),
  ('wrong part byte count',lambda b,m:b['archive_representation']['parts'][0].update(bytes=1)),
  ('bool part count',lambda b,m:b['archive_representation']['parts'][0].update(bytes=True)),
  ('duplicate part',lambda b,m:b['archive_representation']['parts'].append(dict(b['archive_representation']['parts'][0]))),
  ('unreadable declared part',lambda b,m:b['archive_representation']['parts'][0].update(path=path('missing'))),
  ('extra representation field',lambda b,m:b['archive_representation'].update(extra=True)),
  ('redundant whole pin in parts mode',lambda b,m:m.pins.update({b['archive_representation']['whole']['path']:b['archive_representation']['whole']['sha256']})),
 ]:
  b,m=fixture(parts=True);mut(b,m);no(name,lambda b=b,m=m:B['archive_bytes'](b,m))
 b,m=fixture();b['archive_representation']['whole']['bytes']=256*2**20+1
 # Change only supplied manifest bytes too; refusal must be the explicit cap.
 manifest={'archive':b['archive_representation']['whole'],'proof_acceptance':False,'full_port_complete':False}
 data=B['encode'](manifest);b['preservation_manifest']=descriptor(path('oversized-manifest'),data)
 m.pins[b['preservation_manifest']['path']]=b['preservation_manifest']['sha256'];m.buffers[b['preservation_manifest']['path']]=data
 no('whole representation cannot exceed256MiB',lambda:B['archive_bytes'](b,m))
 b,m=fixture(parts=True)
 no('parts never synthesize a mandatory whole read',lambda:m.raw({k:b['archive_representation']['whole'][k]for k in ('path','sha256')}))
 history={'fictional':True};hr=m.add_history(history)
 yes('history bytes are canonical and hash-bound',lambda:check(m.raw(hr)==B['encode'](history)))
 yes('equal existing history rereads without overwrite',lambda:check(m.add_history(history)==hr))
 no('changed existing history refuses',lambda:m.add_history({'fictional':False}))
 inert={k:None for k in B['BINDING_KEYS']};inert.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',
   all_jobs_since_disposition_listed=False,all_command_receipts_listed=False,proof_acceptance=False,full_port_complete=False)
 no('null inert binding cannot materialize preparation',lambda:B['prepare'](inert,{}))
 for key in B['BINDING_KEYS']:
  bad=dict(inert);del bad[key];no('closed binding requires '+key,lambda bad=bad:B['prepare'](bad,{}))

saved=[]
def denied(*a,**k):raise AssertionError('forbidden I/O/process/network in pure source tests')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
                  (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
                  (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:checks()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_builder_partial_source_checks_v1','source_only':True,
 'all_passed':True,'check_count':len(cases),'checks':cases,'source_pins':source_pins,
 'complete_actual_boundary_or_audit_validated':False,'actual_input_resource_process_or_archive_access':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
