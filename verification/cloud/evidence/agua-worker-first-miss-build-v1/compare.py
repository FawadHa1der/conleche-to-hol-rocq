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


import re
from rocq_group_report import report, uncomment
from rocq_trailing_queries import QUERY
from rocq_joint_review import project, FLAGS

ordered = [
    "AguaLPendingRuleDeclKeep",
    "AguaLPendingRuleHeaders",
    "AguaLPendingRulePublish",
    "AguaLPendingRuleBasis",
    "AguaLPendingRuleBasisRom",
    "AguaLPendingRuleRomSpan",
    "AguaLPendingRuleRomCi",
    "AguaLPendingRuleRomRow",
    "AguaLPendingRuleRomResolved",
    "X64ReaderNumericStep",
    "X64ReaderNumericCut",
    "X64ReaderNumericBytes",
    "X64ProbeNumericBytes",
    "X64ReaderNumericCalls",
    "X64ProbeNumericCall",
    "X64ProbeNumericHead",
    "X64ProbeNumericMiss",
    "X64ReaderNumericFrames",
    "X64ReaderNumericTrace",
    "X64FirstNumericTraversal",
    "X64DriverNumericFirstMiss",
    "X64DriverNumericOrder",
    "X64DriverNumericOrdered",
    "X64ReplyRows",
    "X64ReplyResult",
    "X64ReplyStatus",
    "X64ReplyFinish",
    "X64ReplyRoute",
    "X64ReplyDone",
    "X64ReplyFrame",
    "X64ReplyChoice",
    "X64ReplyContinuation",
    "X64ReplyMapped",
    "X64ActualCheckA",
    "X64ActualSource",
    "X64ActualOwnership",
    "X64ActualStatus",
    "X64ActualReply",
    "X64ActualAligned",
    "X64DriverNumericAligned",
    "X64SeqStatic",
    "X64SeqHidden",
    "X64SeqHost",
    "X64SeqNumeric",
    "X64SeqReturn",
    "X64SeqDomain",
    "X64ReplyAgreement",
    "X64SeqTrace",
    "X64DriverNumericReturn",
    "X64ReaderChunks",
    "X64ReaderStores",
    "X64ReaderPlacement",
    "X64ReaderEntry",
    "X64ReaderLate",
    "X64ReaderInputs",
    "X64ReaderMapped",
    "X64AlignedReaderReplyAssumptions"
]
direct, paired, combined = ordered[:9], ordered[9:-1], ordered[-1]
prior = 'agua-worker-presize-build-v2'
old = saved(prior)
need(digest(old) == '88feb21368d47d0197c62baa39aad476ce9ecc513ba0147bfb8fb5ef7ecca0b1', 'base plan')
before = json.loads(old)
targets = before['targets'] + direct + [
    'X64DriverNumericOrdered', 'X64ReplyMapped', 'X64DriverNumericAligned',
    'X64DriverNumericReturn', 'X64ReaderMapped', combined]
trial, info = compare(old, targets)
graph = json.loads(trial[0])
modules = graph['modules']
need(all(modules[n] == row for n, row in before['modules'].items())
     and graph['order'][:len(before['order'])] == before['order']
     and len(before['targets']) == 65 and len(targets) == 80, 'changed predecessor')
# Thirty-one additional prerequisites are already in the saved joint graph.
origins = ['agua-worker-call-audit-v1','agua-worker-nstr-entry-v5','x64-rom-eq-return-v3']
earlier = project(origins + [prior])
known = earlier.plan['modules']
extra = modules.keys() - before['modules'].keys() - set(ordered)
need(len(extra) == 31 and modules.keys() - known.keys() == set(ordered) and
     all(modules[k] == known[k] for k in modules.keys() & known.keys()), 'unexpected dependencies')
info['added_from_prior_union'] = sorted(extra)
raw = {n:Path(modules[n]['path']).read_bytes() for n in ordered}
groups = {}
for n in direct + paired:
    source = uncomment(raw[n].decode())
    proofs = re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', source, re.M)
    local = re.findall(r'^Local (?:Theorem|Lemma|Corollary) (\w+)', source, re.M)
    need(proofs and len(proofs) == len(set(proofs)) and
         len(proofs) + len(local) == source.count('Qed.'), n)
    need(not re.search(r'\b(?:admit|Admitted|Axioms?|Abort|Parameters?|Hypotheses|Hypothesis|native_cast_no_check|vm_cast_no_check|exact_no_check)\b',source), n)
    groups[n] = ['ConLeche.'+n+'.'+n+'.'+p for p in proofs]
    if n in direct:
        matched, = QUERY.finditer(raw[n])
        need(matched[1].decode().split() == groups[n] and matched.end() == len(raw[n]) and
             raw[n].count(b'Print Assumptions') == 1, 'direct queries')
    else:
        need(b'Print Assumptions' not in raw[n], 'unexpected extra query')
need(sum(len(groups[n]) for n in direct) == 128 and sum(len(groups[n]) for n in paired) == 406, 'group sizes')
queries = {k:groups[k] for k in paired}
need(report(queries) == raw[combined], 'report content')
manifest = dict(report=combined, report_sha256=digest(raw[combined]), files=len(paired),
                names=406, queries=queries, **FLAGS)
delta = encode(pack(shared, *trial))
for path, data in [('delta.json',delta), ('queries.json',(json.dumps(manifest, indent=2)+'\n').encode())]:
    if sys.argv[1:] == ['--stage']:
        with (here/path).open('xb') as out:
            out.write(data)
    need((here/path).read_bytes() == data,'changed plan or manifest')
joint = project(origins + [here.name])
need(earlier.info['closure_sha256'] == '907fd9f019da539aff299bffa064601d4f0a00437e74d1fb009348867dd5fc01'
     and all(joint.plan['modules'][n] == r for n,r in earlier.plan['modules'].items())
     and joint.plan['targets'][:180] == earlier.plan['targets']
     and joint.plan['order'][:7664] == earlier.plan['order'] and len(joint.plan['order']) == 7721 and
     len(joint.plan['targets']) == 195 and joint.info['imports'] == 112020, 'earlier kernel selection changed')
info.update(groups=groups, new_queries=sum(map(len,groups.values())),
            joint={key:joint.info[key] for key in ['modules','targets','imports','kernel_inputs','closure_sha256']},
            **FLAGS)
print(json.dumps(info,indent=2))
