#!/bin/bash
set -Ceuo pipefail
export GIT_NO_LAZY_FETCH=1
d=$(dirname "$0")
python3 -B - "$d" <<'PY'
import os,sys,subprocess,tempfile,hashlib
from pathlib import Path
rules=Path(sys.argv[1])/'rules.txt'
lines=rules.read_text().splitlines()
assert lines[0]=='/*' and len(lines)==141 and all(n.startswith('!/') for n in lines[1:])
with tempfile.TemporaryDirectory(prefix='synthetic-sparse-') as folder:
 root=Path(folder)
 def git(*cmd,data=None):
  return subprocess.run(['git',*cmd],cwd=root,input=data,stdout=subprocess.PIPE,check=True).stdout
 git('init','-q')
 selected={n[2:] for n in lines[1:]}
 other={'file.v','verification/logs/rocq-more.log','verification/logs/rocq-general-stage-timing.log.sha256','verification/logs/old/rocq-general-stage-timing.log','verification/cloud/evidence/native-conagua-default-failure-preservation-v4/archive-parts-v4/split-manifest.json'}
 allbytes={n:hashlib.sha256(n.encode()).digest() for n in selected|other}
 for n,raw in allbytes.items():
  p=root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
 git('add','--','.')
 git('-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','Fixture')
 (root/'untracked').write_bytes(b'keep')
 for i in range(2):
  git('sparse-checkout','set','--no-cone','--no-sparse-index','--stdin',data=rules.read_bytes())
  assert (root/'.git/info/sparse-checkout').read_bytes()==rules.read_bytes()
  assert all(not os.path.lexists(root/p) for p in selected)
  assert all((root/p).read_bytes()==allbytes[p] for p in other)
  assert git('status','--porcelain')==b'?? untracked\n'
  print('round',i+1,'excluded',len(selected),'materialized',len(other))
  git('sparse-checkout','disable')
  assert all((root/p).read_bytes()==raw for p,raw in allbytes.items())
  assert git('status','--porcelain')==b'?? untracked\n' and (root/'untracked').read_bytes()==b'keep'
  print('restored',len(allbytes),'config present',(root/'.git/info/sparse-checkout').exists())
PY
