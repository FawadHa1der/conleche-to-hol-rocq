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
    new, pins = replan(old, digest(old), ['X64RomVectorTail', 'X64DriverReservedCalls'], extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


from rocq_group_report import report, uncomment
import re

trial = saved('x64-rom-reserved-return-v1')
old = json.loads(trial)
rocq = cloud.parents[1] / 'rocq'
original = uncomment((rocq/'X64DriverRomLs.v').read_text()).split('Theorem mapped_list ', 1)[1].split('Proof.', 1)[0]
extended = uncomment((rocq/'X64DriverReservedReturn.v').read_text()).split('Theorem mapped_reserved ', 1)[1].split('Proof.', 1)[0]
need(original.endswith(' y).\n') and extended == original[:-3] + ' /\\\n    ToReservedReturn b G input pins y).\n',
     'the old premises and conclusion must be retained')
query = json.loads((here / 'queries.json').read_text())
targets = ["X64DriverRomVector","X64DriverRomNamesLoop","X64DriverRomPair","X64RomPairAssumptions","X64DriverInitialReader","X64InitialReaderAssumptions","X64DriverRomLs","X64RomLsAssumptions","X64DriverReservedCalls","X64ReservedCallAssumptions","X64DriverReservedReturn","X64ReservedReturnAssumptions","X64DriverFrontPair","X64FrontPairAssumptions"]
names = ["X64FrontCallBytes","X64FrontCallFrame","X64FrontCall","X64FrontRun","AguaLCheckLoadedFront","X64DriverFrontPair"]
need(query['files'] == len(names) and list(query['queries']) == names
     and query['names'] == 46 and query['report'] == targets[-1]
     and old['targets'] == targets[:-2], 'wrong source or target set')
proofs = 0
for n in names:
    src = uncomment((cloud.parents[1] / 'rocq' / (n + '.v')).read_text())
    need(src.strip().endswith('End ' + n + '.') and src.count('Proof.') == src.count('Qed.'), n)
    proofs += src.count('Proof.')
    public = re.findall(r'^(?:Lemma|Theorem) (\w+)', src, re.M)
    need(['ConLeche.' + n + '.' + n + '.' + key for key in public] == query['queries'][n],
         'incomplete report ' + n)
data = report(query['queries'])
need(proofs == 49 and sum(map(len, query['queries'].values())) == 46 and
     data == (cloud.parents[1] / 'rocq' / (targets[-1] + '.v')).read_bytes()
     and digest(data) == query['report_sha256'], 'wrong theorem inventory')
sources, summary = compare(trial, targets)
modules = json.loads(sources[0])['modules']
compiled = json.loads(saved('x64-rom-pair-report-v8'))
strengthened = 'X64DriverReservedCalls'
source = (rocq/(strengthened+'.v')).read_bytes()
for line in (b'        U (regs (machine final) R14) <= 4611686018427366514 /\\\n',
             b'      split; [rewrite (pub_fuel _ _ _ _ _ _ _ _ PublishedRun); exact Fuel|].\n'):
    need(source.count(line)==1, 'unexpected fuel projection')
    source = source.replace(line, b'')
need(digest(source) == old['modules'][strengthened]['sha256']
     and modules[strengthened]['imports'] == old['modules'][strengthened]['imports'],
     'different preimage of strengthened return')
need(all(modules[n] == row for n, row in compiled['modules'].items()) and
     all(modules[n] == row for n, row in old['modules'].items()
         if n not in ('X64RomVectorTail', strengthened))
     and modules.keys() - old['modules'].keys() == set(names + [targets[-1]]), 'changed closure')
if sys.argv[1:] == ['--save']:
    with (here / 'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
summary.update(compiler_plan=len(compiled['modules']), new_sources=sorted(modules.keys()-compiled['modules'].keys()),
               prior_sources=len(old['modules']), added_sources=names + [targets[-1]],
               queries=query['names'], proof_acceptance=False, full_port_complete=False)
print(json.dumps(summary, indent=2, sort_keys=True))
