"""Check a staged-source plan against published archives only. No access to live trials."""
import json
from pathlib import Path
import shlex
import sys

folder = Path(__file__).resolve().parent
sys.path.insert(0, str(folder.parents[1]))
import rocq_staged_sources as s
from rocq_diagnostic_archive import digest, encode, need, parse

generation = int(folder.name.rsplit('-v',1)[1])
expected = {3:(32,105861,1330310154,1530847232),4:(21,36645,630200807,698167296)}[generation]
_,pins,trials = s.recent(generation)
other = 7-generation
other_names = parse(s.committed(s.EVIDENCE/f'rocq-staged-sources-v{other}'/'manifest.json',
                                s.NEW_MANIFESTS[other]))['trials']
need(not set(pins).intersection(other_names),'overlap between generations')
audit = parse((folder.parent/'agua-worker-call-audit-v1/launch-tool-return.json').read_bytes())
live = {Path(w).name for w in shlex.split(audit['arguments']['cmd'])}
live.update(('agua-worker-nstr-entry-v5','x64-rom-eq-return-v3','agua-worker-list-stores-v2'))
need(not live.intersection(pins),'active origin in roster')

raw = (folder/'plan.json').read_bytes()
rows = parse(raw)['trials']
doc = dict(schema=generation,base=s.retry.V4 if generation == 3 else None,archives=pins,
           trials=rows,manifest_sha256=s.NEW_MANIFESTS[generation],**s.FLAGS)
need(raw == encode(doc)+b'\n' and rows.keys() == pins.keys(),'wrong plan')
if generation == 3:
    _,base = s.retry.read_base(s.committed(s.BASE_ARCHIVE,s.retry.V4))
count = size = estimate = 0
for name,row in rows.items():
    parts = s.EVIDENCE/name
    if generation == 3:
        root,tree = s.retry.decode(base,s.retry.V4,s.committed(parts/'build.retry.xz',pins[name]))
    else:
        root,tree = s.retry.read_base(s.committed(parts/'build.tar.gz',pins[name]))
    need(root == name,'wrong archive root')
    spec = trials[name]
    selected = s.sources(name,tree,spec)
    extra = {}
    if generation == 4:
        stamps = row['source_times']
        need(stamps.keys() == selected.keys(),'wrong source time set')
        for path,attrs in selected.items():
            archived = attrs[2]
            stamp = stamps[path]
            need(type(stamp) is int and 0 <= stamp < 2**63 and
                 (abs(stamp-archived) <= 256 or archived%10**9 == 0 and archived <= stamp < archived+10**9),
                 'time differs from archive')
            attrs[2] = stamp
        extra['source_times'] = stamps
    need(row == dict(selection_sha256=digest(encode(selected)),count=spec['count'],bytes=spec['bytes'],**extra)
         and len(selected) == row['count'] and sum(m[-1] for m in selected.values()) == row['bytes'],
         'wrong selection: ' + name)
    count += row['count']
    size += row['bytes']
    estimate += sum((m[-1]+4095)//4096*4096 for m in selected.values())
    del tree,selected
need((len(rows),count,size,estimate) == expected,'unexpected totals')
print(json.dumps(dict(trials=len(rows),files=count,logical_bytes=size,estimated_4K_bytes=estimate,
                      plan_sha256=digest(raw),**s.FLAGS),sort_keys=True))
