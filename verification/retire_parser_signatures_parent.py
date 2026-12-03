"""Authorized retirement of the superseded idle Signatures parent only."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import signal
import time

R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out=L/'hol-decoder-retirement-55701.json';assert not out.exists()
names=[('signatures',55701,'b83cfe77c8c3a6b7327603f237218c37ed1f7268e6d20a376f95678664bfc582'),
       ('hypotheses',56082,'61db03141a53ef3b13ed04e5cba27c68751dd95dd784058d9c42d6e366addc0a'),
       ('outcomes',57422,'5a464319f510d9dec362affcf431a2294ea38c089d45cbd6ffd10e7c27e7c1ee')]
receipts={}
for tag,pid,h in names:
 p=L/('hol-decoder-'+tag+'-warm-checkpoint.json');assert sha(p)==h
 d=json.loads(p.read_text());assert d['parent_pid']==pid
 assert sha(R/d['log'])==d['log_sha256']
 for helper,expected in d.get('helper_sha256',{}).items():assert sha(R/helper)==expected
 assert int((B/('decoder-'+tag+'-server.pid')).read_text())==pid
 assert not(B/('decoder-'+tag+'-active.pid')).exists()
 receipts[tag]={'path':str(p.relative_to(R)),'sha256':h,'data':d}
assert set(receipts['signatures']['data']['baseline_units'])<=set(receipts['hypotheses']['data']['baseline_units'])<=set(receipts['outcomes']['data']['baseline_units'])

def memory():
 d={line.split(':')[0]:int(line.split()[1])for line in Path('/proc/meminfo').read_text().splitlines()if ':'in line}
 return {k:d[k]for k in ['MemAvailable','MemFree','Buffers','Cached']}

def identity_once(pid):
 p=Path('/proc')/str(pid)
 if not p.exists():return {'pid':pid,'state':'absent','children':[],'rss_kib':0}
 fields=(p/'stat').read_text().rsplit(')',1)[1].split()
 children=[]
 for task in (p/'task').iterdir():children+=(task/'children').read_text().split()
 info={'pid':pid,'state':fields[0],'start_ticks':int(fields[19]),'children':children,
       'rss_kib':next((int(line.split()[1])for line in (p/'status').read_text().splitlines()if line.startswith('VmRSS:')),0)}
 if fields[0]!='Z':
  info['command']=(p/'cmdline').read_bytes().replace(b'\0',b' ').decode()
  info['executable']=os.readlink(p/'exe')
  info['memory_kib']={line.split(':')[0]:int(line.split()[1])for line in (p/'smaps_rollup').read_text().splitlines()if ':'in line and line.split(':')[0]in ['Rss','Pss','Private_Clean','Private_Dirty']}
 return info

def identity(pid):
 for _ in range(8):
  try:return identity_once(pid)
  except(FileNotFoundError,ProcessLookupError):time.sleep(.02)
 return identity_once(pid)

before=identity(55701)
saved=next(x for x in json.loads((L/'hol-decoder-retirement-54461.json').read_text())['preserved_after'] if x['pid']==55701)
assert before['start_ticks']==saved['start_ticks'] and before['command']==saved['command']
assert not before['children'] and before['state']not in['Z','absent']
for _,pid,_ in names[1:]:
 state=identity(pid);assert state['state']not in['Z','absent']and not state['children']and str(B/'kernel')in state['command']
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Root-authorized retirement of the older superseded idle Signatures server after the sealed Outcomes extension. Current Outcomes and immediate prior Hypotheses remain live. No proof/source/object/interface/log artifact is deleted or rewritten.',
 'helper_sha256':sha(Path(__file__)),'receipts':{k:{a:b for a,b in v.items()if a!='data'}for k,v in receipts.items()},
 'inventory_retained_in_current_and_prior':True,'before':before,'memory_before_kib':memory(),'status':'identity_verified_before_stop'}
out.write_text(json.dumps(report,indent=2)+'\n')
now=identity(55701);assert now['start_ticks']==before['start_ticks']and now['command']==before['command']and not now['children']
assert not(B/'decoder-signatures-active.pid').exists()
os.kill(55701,signal.SIGTERM);deadline=time.monotonic()+8
while time.monotonic()<deadline:
 now=identity(55701)
 if now['state']in['Z','absent']:break
 time.sleep(.1)
assert now['state']in['Z','absent']and not now['children']and now['rss_kib']==0
report.update(after=now,signal='SIGTERM',preserved_after=[])
for tag,pid,_ in names[1:]:
 state=identity(pid);assert state['state']not in['Z','absent']and not state['children']and str(B/'kernel')in state['command']
 assert not(B/('decoder-'+tag+'-active.pid')).exists()
 report['preserved_after'].append(state)
for v in receipts.values():assert sha(R/v['path'])==v['sha256']
report['memory_after_kib']=memory();report['available_gain_kib']=report['memory_after_kib']['MemAvailable']-report['memory_before_kib']['MemAvailable']
report['retired_private_memory_kib']=before['memory_kib']['Private_Clean']+before['memory_kib']['Private_Dirty']
report['status']='retired_current_and_prior_preserved';report['zombie_note']='A zombie has no resident memory and awaits PID1 reaping.'
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'receipt':str(out.relative_to(R)),'sha256':sha(out),'private_freed_kib':report['retired_private_memory_kib'],'available_gain_kib':report['available_gain_kib'],'preserved':[57422,56082]}))
