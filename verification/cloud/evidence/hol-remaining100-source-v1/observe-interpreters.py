"""Read only the six contract-selected binaries, no whole-prefix scan or job."""
import hashlib,json,struct,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
from hol_remaining100_snapshot_v1 import Snapshot
import hol_remaining100_contract_v1 as c
s=Snapshot();data=c.load_contract(s);c.check_tool_identities(s,data)
rows=[]
for supplied,expected in data['selected_executable_identities'].items():
 content=s.read(supplied,expected['sha256']);row={'supplied_path':supplied,**expected}
 if content.startswith(b'#!'):
  first=content.split(b'\n',1)[0].decode('ascii');words=first[2:].strip().split()
  assert len(words)==1 and Path(words[0]).is_absolute(),('unsupported interpreter chain',supplied,first)
  assert words[0]==data['prefix']+'/bin/ocamlrun',('unexpected bytecode interpreter',first)
  assert words[0]in data['selected_executable_identities']
  row.update(format='OCaml bytecode with absolute shebang',shebang=first,selected_interpreter=data['selected_executable_identities'][words[0]])
 elif content.startswith(b'\x7fELF'):
  assert content[4:6]==b'\x02\x01',('not ELF64 little-endian',supplied)
  offset=struct.unpack_from('<Q',content,32)[0];size,count=struct.unpack_from('<HH',content,54)
  interpreters=[]
  for i in range(count):
   at=offset+i*size
   if struct.unpack_from('<I',content,at)[0]==3:
    start=struct.unpack_from('<Q',content,at+8)[0];n=struct.unpack_from('<Q',content,at+32)[0]
    interpreters.append(content[start:start+n].rstrip(b'\0').decode())
  row.update(format='native ELF64',os_interpreter_names_from_ELF_only=interpreters)
 else:raise AssertionError(('unsupported selected executable format',supplied))
 rows.append(row)
assert len(rows)==6
bindings=s.finish()
record={'schema':'hol_remaining100_selected_interpreter_observation_v1','source_contract_sha256':c.CONTRACT_SHA,
 'candidate_freeze_sha256':hashlib.sha256((HERE/'freeze.json').read_bytes()).hexdigest(),
 'selected_executables':rows,'terminal_bindings':bindings,'whole_prefix_scanned':False,'proof_compiler_native_or_lock_jobs_executed':False,
 'system_loader_or_shared_libraries_read_or_attested':False,'full_port_complete':False,'proof_acceptance':False,
 'configured_chain':'env -i -> pinned native ocamlc.opt/ocamlobjinfo.opt or ocamlrun; ocamlc preprocessor uses pinned /bin/sh -> selected camlp5r -> its exact selected ocamlrun shebang. Files and aliases are pinned; this is not execution tracing.'}
with (HERE/'interpreter-chain.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'formats':[(Path(r['supplied_path']).name,r['format'],r.get('shebang'))for r in rows], 'record_sha256':hashlib.sha256((HERE/'interpreter-chain.json').read_bytes()).hexdigest()}))
