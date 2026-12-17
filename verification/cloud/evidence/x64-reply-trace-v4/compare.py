"""Compare the target planner and full planner on saved source selections."""
from pathlib import Path
import json
import sys
import time

here = Path(__file__).resolve().parent
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_incremental import need
from rocq_plan_delta import digest, encode, pack, unpack

native = Path('/workspace/.proof-native')
roots = [here.parent / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']
base = (here.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
shared, _ = unpack(base, json.loads((here.parent / 'agua-output-report-v1/delta.json').read_bytes()))


def saved(name):
    raw, _ = unpack(shared, json.loads((here.parent / name / 'delta.json').read_bytes()))
    return raw


def compare(old, targets):
    started = time.monotonic()
    new, pins = replan(old, digest(old), edits, extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


import re
from rocq_joint_review import project, FLAGS

previous = 'x64-reply-trace-v3'
old = saved(previous)
need(digest(old) == '08bc5fe36e09294cc9c3809e3861aea8840585ade6e801df325d371c44bfaee9', 'old selection')
edits = ["X64DriverNumericAligned","X64SeqReturn"]
before = json.loads(old)
targets = before['targets'][-6:]
need(targets == ['X64DriverNumericOrdered', 'X64ReplyMapped', 'X64DriverNumericAligned',
                 'X64DriverNumericReturn', 'X64ReaderMapped', 'X64AlignedReaderReplyAssumptions'],
     'wrong diagnostic roots')
trial, info = compare(old, targets)

def statements(data):
    text, count = re.subn(rb'\bProof\.(?s:.*?)\bQed\.', b'', data)
    need(count and count == data.count(b'Proof.') == data.count(b'Qed.'), 'proof structure')
    return text


for name in edits:
    row = before['modules'][name]
    source = (here.parents[3] / row['path']).read_bytes()
    prior = (here / 'initial' / (name+'.v.txt')).read_bytes()
    prior_statement = statements(prior)
    need(digest(prior) == row['sha256'] != digest(source) and
         prior_statement == statements(source), 'statement or query change')
    need(not re.search(rb'\b(?:Admitted|admit|Axioms?|Abort|native_cast_no_check|vm_cast_no_check|exact_no_check|Conjecture|Hypotheses|Hypothesis|Parameters?)\b', source),
         'prohibited keyword')
    row['sha256'] = digest(source)
current = json.loads(trial[0])
need(len(current['modules']) == 1881 and
     all(before['modules'][n] == row for n,row in current['modules'].items()),
     'diagnostic changed other rows')
need(current == before, 'changed traversal')
delta = encode(pack(shared, *trial))
if sys.argv[1:] == ['--stage']:
    with (here/'delta.json').open('xb') as out:
        out.write(delta)
need((here/'delta.json').read_bytes()==delta, 'wrong retry delta')
info.update(edits=edits, diagnostic_only=True, **FLAGS)
print(json.dumps(info, indent=2))
