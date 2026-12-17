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
    new, pins = replan(old, digest(old), [], extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


from rocq_joint_review import FLAGS, FIRST, project
from rocq_incremental import WORKER_PRESIZE_TARGETS, WORKER_PRESIZE_CLOSURE_SHA256, closure_digest

origins = [FIRST, 'agua-worker-nstr-entry-v5', 'x64-rom-eq-return-v3', 'agua-worker-first-miss-build-v7']
old = saved('agua-worker-presize-audit-v3')
before = json.loads(old)
need(tuple(before['targets']) == WORKER_PRESIZE_TARGETS and
     closure_digest(before['modules'],before['targets']) == WORKER_PRESIZE_CLOSURE_SHA256,
     'previous audit selection')
full = project(origins)
new = full.plan
need(len(new['targets']) == len(set(new['targets'])) == 195 and
     new['module_count'] == 7721 and full.info['imports'] == 112020 and
     full.info['kernel_inputs'] == 15450, 'unexpected graph')
trial, info = compare(old, new['targets'])
need(json.loads(trial[0]) == new and encode(pack(shared,*trial)) == full.delta, 'union mismatch')


def verify_included(earlier, selected):
    for key in ('targets','order'):
        keep = set(earlier[key])
        need([n for n in selected[key] if n in keep] == earlier[key], 'changed earlier '+key)
    need(all(selected['modules'][n] == r for n,r in earlier['modules'].items()),
         'changed earlier module')
    need(closure_digest(selected['modules'], earlier['targets']) ==
         closure_digest(earlier['modules'], earlier['targets']), 'changed dependency closure')


verify_included(before,new)
pins = project(origins[:3]+['agua-worker-pins-build-v3'])
need(pins.info['closure_sha256']=='2f86322c7e4973370557cbe46b6d3cbc7d7423a3308b04eecf1fb81f994f624b',
     'previous 174 targets')
verify_included(pins.plan,new)
need(new['targets'] == before['targets'] + ["AguaLPendingRuleDeclKeep","AguaLPendingRuleHeaders","AguaLPendingRulePublish","AguaLPendingRuleBasis","AguaLPendingRuleBasisRom","AguaLPendingRuleRomSpan","AguaLPendingRuleRomCi","AguaLPendingRuleRomRow","AguaLPendingRuleRomResolved","X64DriverNumericOrdered","X64ReplyMapped","X64DriverNumericAligned","X64DriverNumericReturn","X64ReaderMapped","X64AlignedReaderReplyAssumptions"] and
     new['order'][:7664] == before['order'] and
     full.info['closure_sha256'] == 'f311726ec420443893f1c4b591eee36b11b4f5db725fd2dc3fdd5bc1ca66c8e6','unexpected changes to previous order')
if sys.argv[1:] == ['--stage']:
    with (here/'delta.json').open('xb') as out:
        out.write(full.delta)
need((here/'delta.json').read_bytes()==full.delta, 'different pinned plan')
info.update(assignment=full.info['assignment'], closure_sha256=full.info['closure_sha256'],
            kernel_inputs=full.info['kernel_inputs'], earlier_targets=[174,180], **FLAGS)
print(json.dumps(info,indent=2))
