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


trial = saved('agua-worker-pi-inputs-v1')
older = json.loads(trial)
prior = json.loads(saved('agua-worker-list-stores-v2'))
targets = ["AguaLPendingTempListHandoff","AguaLPendingTempListTyped","AguaLPendingTempListAfterRemaining","AguaLPendingTempListAfterStoreCases","AguaLPendingTempListAfterRom","AguaLPendingTempListAfterReserved","AguaLPendingTempListAfterLevelGet","AguaLPendingTempListAfterParsed","AguaLPendingTempListAfterDivision","AguaLPendingTempListAfterPiJoin","AguaLListWorkerAssumptions","AguaLPendingTempListPiLeaves","AguaLPendingTempListAfterFrontierStores","AguaLPendingTempListAfterPublished","AguaLListPublicationAssumptions","AguaLPendingTempListPiRows","AguaLPendingTempListPiResolved"]
need(targets[:len(older['targets'])] == older['targets'], 'different target prefix')
sources, report = compare(trial, targets)
modules = json.loads(sources[0])['modules']
known = prior['modules']
need(all(modules[k] == v for k, v in older['modules'].items())
     and all(modules[k] == v for k, v in known.items() if k in modules), 'source or dependency drift')
added = sorted(modules.keys() - older['modules'].keys())
fresh = sorted(modules.keys() - known.keys())
need(added == sorted(["AguaLPendingTempListPiTables","AguaLPendingTempListPiInitial","AguaLPendingTempListPiMerge","AguaLPendingTempListPiReflag","AguaLPendingTempListPiUpdate","AguaLPendingTempListPiFrame","AguaLPendingTempListPiCode","AguaLPendingTempListPiPrefix","AguaLPendingTempListPiResolved"]) and fresh == sorted(["AguaLArenaStoreReflag","AguaLListPublicationAssumptions","AguaLListWorkerAssumptions","AguaLPendingPromoteCopy","AguaLPendingTempListAfterColumn","AguaLPendingTempListAfterColumnArgs","AguaLPendingTempListAfterColumnPut","AguaLPendingTempListAfterDirect","AguaLPendingTempListAfterDivEntry","AguaLPendingTempListAfterDivFlow","AguaLPendingTempListAfterDivTier","AguaLPendingTempListAfterDivision","AguaLPendingTempListAfterFrontier","AguaLPendingTempListAfterFrontierBase","AguaLPendingTempListAfterFrontierCode","AguaLPendingTempListAfterFrontierCopy","AguaLPendingTempListAfterFrontierInsert","AguaLPendingTempListAfterFrontierMad","AguaLPendingTempListAfterFrontierMove","AguaLPendingTempListAfterFrontierOffsets","AguaLPendingTempListAfterFrontierParsers","AguaLPendingTempListAfterFrontierReach","AguaLPendingTempListAfterFrontierReset","AguaLPendingTempListAfterFrontierShape","AguaLPendingTempListAfterFrontierStores","AguaLPendingTempListAfterFrontierTrace","AguaLPendingTempListAfterFrontierUtf8","AguaLPendingTempListAfterHigh","AguaLPendingTempListAfterIw","AguaLPendingTempListAfterLevelGet","AguaLPendingTempListAfterListStores","AguaLPendingTempListAfterName","AguaLPendingTempListAfterNode","AguaLPendingTempListAfterParseFrame","AguaLPendingTempListAfterParseLoop","AguaLPendingTempListAfterParsed","AguaLPendingTempListAfterPi","AguaLPendingTempListAfterPiArm","AguaLPendingTempListAfterPiCopy","AguaLPendingTempListAfterPiFrame","AguaLPendingTempListAfterPiHigh","AguaLPendingTempListAfterPiJoin","AguaLPendingTempListAfterPiLoop","AguaLPendingTempListAfterPiPaths","AguaLPendingTempListAfterPiStore","AguaLPendingTempListAfterPiTier","AguaLPendingTempListAfterPublish","AguaLPendingTempListAfterPublishNode","AguaLPendingTempListAfterPublishParse","AguaLPendingTempListAfterPublishPi","AguaLPendingTempListAfterPublishRom","AguaLPendingTempListAfterPublished","AguaLPendingTempListAfterReachColumn","AguaLPendingTempListAfterReserve","AguaLPendingTempListAfterReserved","AguaLPendingTempListAfterRom","AguaLPendingTempListAfterRomCopy","AguaLPendingTempListAfterRomPaths","AguaLPendingTempListAfterRomRead","AguaLPendingTempListAfterRomStack","AguaLPendingTempListAfterScratch","AguaLPendingTempListAfterTagged","AguaLPendingTempListAfterTier","AguaLPendingTempListPiArgs","AguaLPendingTempListPiArm","AguaLPendingTempListPiColumn","AguaLPendingTempListPiColumnPut","AguaLPendingTempListPiKeep","AguaLPendingTempListPiLeaves","AguaLPendingTempListPiLocate","AguaLPendingTempListPiMax","AguaLPendingTempListPiMemo","AguaLPendingTempListPiResult","AguaLPendingTempListPiRows","AguaLPendingTempListPiSource","AguaLPendingTempListPiStore","AguaLPendingTempListPiWalk","AguaLPendingTempListPiWrapper","AguaLPendingTempListPiZero","AguaLPendingTempListPiTables","AguaLPendingTempListPiInitial","AguaLPendingTempListPiMerge","AguaLPendingTempListPiReflag","AguaLPendingTempListPiUpdate","AguaLPendingTempListPiFrame","AguaLPendingTempListPiCode","AguaLPendingTempListPiPrefix","AguaLPendingTempListPiResolved"]),
     'unexpected additions ' + str(added) + ' or compiles ' + str(fresh))
if sys.argv[1:] == ['--save']:
    with (here/'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
report.update(new_sources=fresh, compiler_plan=len(modules)-len(fresh),
              prior_plan=len(older['modules']), proof_acceptance=False, full_port_complete=False)
print(json.dumps(report, indent=2, sort_keys=True))
