"""Compare the generation 2 plan with the published retry counts and current audit."""
from pathlib import Path
import json
import shlex
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import rocq_staged_sources as s
from rocq_diagnostic_archive import digest, encode, need, parse

root = Path(__file__).resolve().parent
data = (root / 'plan.json').read_bytes()
plan = parse(data)
pins = s.roster_v2()
legacy = parse((root.parent/'rocq-staged-sources-v1/plan.json').read_bytes())
need(len(pins) == 27 and not set(pins).intersection(legacy['archives']), 'unexpected generation overlap')
expected = dict(schema=2, base=s.retry.V4, archive_set_sha256=s.V2_ARCHIVES,
                publication_set_sha256=s.V2_RECORDS, archives=pins, trials=plan['trials'], **s.FLAGS)
need(encode(expected) + b'\n' == data and pins.keys() == plan['trials'].keys(), 'different plan')
audit = parse((root.parent/'agua-worker-call-audit-v1/launch-tool-return.json').read_bytes())
paths = {Path(w).name for w in shlex.split(audit['arguments']['cmd'])}
need(not paths.intersection(pins), 'live origin in roster')
early = {r['build']:r for r in parse((root.parent/s.SUMMARY).read_bytes())['retries']}
count = total = 0
for name,row in plan['trials'].items():
    record = early[name] if name in early else parse((root.parent/name/'archive.json').read_bytes())
    need(record['archive_sha256'] == pins[name] and record['build'] == name
         and (record['failed'] > 0 or record['resource_stop'])
         and record['reused'] == row['count'] and 0 < row['bytes'] < record['retained_bytes']
         and s.SHA256.fullmatch(row['selection_sha256']), 'selection differs: ' + name)
    count += row['count']
    total += row['bytes']
need(count == 78025, 'unexpected total')
print(json.dumps(dict(trials=len(pins), files=count, logical_bytes=total,
                      plan_sha256=digest(data), **s.FLAGS), sort_keys=True))
