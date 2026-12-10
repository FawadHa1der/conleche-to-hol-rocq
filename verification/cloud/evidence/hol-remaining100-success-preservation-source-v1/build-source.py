"""Build source-only successor from pinned reviewed helpers and frozen finite census."""
import ast,hashlib,json
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=E/'hol-remaining100-success-preservation-source-v1';I=E/'hol-remaining100-success-preservation-inventory-v1'
OLD=E/'preserve-hol-completed-audit-failure-v1.py'
OLD_SHA='d5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f'
raw=OLD.read_bytes();assert hashlib.sha256(raw).hexdigest()==OLD_SHA
text=raw.decode();tree=ast.parse(text)
names=('need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes','sha','save',
       'directory_children','inventory','check_member','complete_gzip','check_padding')
defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def segment(n):
    begin=min([n.lineno]+[d.lineno for d in n.decorator_list]);return '\n'.join(text.splitlines()[begin-1:n.end_lineno])
observation=json.loads((I/'inventory-observation.json').read_bytes());inventory=json.loads((I/'inventory.json').read_bytes())
pins={str(I/n):hashlib.sha256((I/n).read_bytes()).hexdigest() for n in
      ('inventory.json','inventory-observation.json','inventory-tool-collection.json','freeze-inventory.py')}
replay=inventory['producer-evidence/20261204T125932-8d2e1aa8b9d540fc9d684d819c72dccc/command.log']['sha256']
header='''"""SOURCE ONLY: byte preservation; future root serial archive job, never proof acceptance."""
import base64,contextlib,datetime,decimal,gzip,hashlib,json,math,os,re,stat,sys,tarfile,zlib
from pathlib import Path
'''
constants={'ROOT':ROOT,'CLOUD':C,'OBS':I/'inventory-observation.json','INV':I/'inventory.json',
 'PLAN':HERE/'extra-controls.json','DEST':E/'hol-remaining100-success-preserved-v1','WORKER':HERE/'worker.py'}
for k,v in constants.items():header+=k+' = Path('+repr(str(v))+')\n'
header+='ROOTS = '+repr(observation['roots'])+'\nBASE_PINS = '+repr(pins)+'\n'
header+='EXTERNAL = '+repr(observation['external_old_payloads'])+'\nREPLAY_SHA = '+repr(replay)+'\n'
header+="STAT_KEYS = ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')\nHEX = re.compile('[0-9a-f]{64}\\\\Z',re.ASCII)\n"
policy={'rss_cap_bytes':2*2**30,'timeout_seconds':600,'reserve_bytes':7*2**30,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'}
header+='POLICY = '+repr(policy)+'\n\n'
source=header+'\n\n'.join(segment(defs[n]) for n in names)+'\n\n'+(HERE/'worker-body.py.txt').read_text()
ast.parse(source)
with (HERE/'worker.py').open('x') as f:f.write(source)
worker_sha=hashlib.sha256(source.encode()).hexdigest()
plan={'schema':'hol_remaining100_success_preservation_controls_v1','extra_controls':{**pins,str(HERE/'worker.py'):worker_sha},
      'destination':str(E/'hol-remaining100-success-preserved-v1'),'policy':policy,
      'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'extra-controls.json').open('x') as f:json.dump(plan,f,sort_keys=True,indent=2);f.write('\n')
conservation={n:hashlib.sha256(ast.dump(defs[n],include_attributes=False).encode()).hexdigest() for n in names}
with (HERE/'inherited-helper-asts.json').open('x') as f:
 json.dump({'source':{'path':str(OLD),'sha256':OLD_SHA},'unchanged_functions':conservation},f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'worker_sha256':worker_sha,'inherited_functions':len(names),'archive_job_executed':False}))
