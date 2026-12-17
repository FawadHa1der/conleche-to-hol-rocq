"""Inspect closed reports in an incomplete diagnostic selection. No proof credit."""
from pathlib import Path
import sys
import json
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_report_extension import inherited, additions, verify_record, summary, digest, encode
from rocq_joint_review import pinned, read, provisional, BASE
from rocq_incremental import need

original = here.parent/'agua-worker-first-miss-build-v1'
catalogue = pinned((original/'comparison.json').read_bytes(), 'dffaaf5d5ececccd34daa1451d93b1aef8bb0fb1a0f729ac81ad22e003442980')
compared = pinned((here/'comparison.json').read_bytes(), 'ab5d2282630e1ee731199f36dbc0fee79f259cfa6ef483e328d85f178f6b6313')
manifest = pinned((original/'queries.json').read_bytes(), '94ce5ce18723cd7352456f52262839f89c9c6238fd01433f74e3e81bbe08de3f')
prior = pinned((here.parent/'agua-worker-presize-build-v2/coverage.json').read_bytes(),
               'e53264a9d5e3d839952e8aafb29e518d153a11cc7c28ae765e0e4e538b19a7c5')
build = BASE/here.name
result = read(build/'result.json')
orig, = read(here/'check-origins.log')['origins']
provisional(catalogue, compared, manifest, prior, result)
need(result['status']=='failed' and result['compile_only'] and not result['recursive_kernel_checked']
     and not result['partial_certificate_issued'] and result['failed_modules'], 'expected diagnostics')
need(digest((build/'source-plan.json').read_bytes())==compared['matched_plan_sha256']
     and digest((build/'source-pins.json').read_bytes())==compared['matched_pins_sha256']
     and digest((build/'result.json').read_bytes())==read(here/'driver-exit.json')['result_sha256'],
     'wrong compiler output')
pins = read(build/'source-pins.json')
live = set(result['compiled_modules']) | set(result['reused_modules'])
bad, blocked = result['failed_modules'], result['blocked_modules']
need(len(live)==orig['verified_successful_compiles'] and len(bad)+len(blocked)==orig['missing_success_markers']
     and len(live)+len(bad)+len(blocked)==len(pins)==6791 and live|bad.keys()|blocked.keys()==pins.keys(),
     'unexpected coverage')
groups, bundles = inherited(prior)
groups.update(additions(catalogue, manifest, list(catalogue['groups'])[:9]))
bundles[manifest['report']] = manifest
need(summary(groups)['group_sha256']=='d54e1413bcfd607fcb1988f5313d1403174a79ceec03dd376bc4d8b11f4959aa', 'wrong group roster')
closed = {k:v for k,v in groups.items() if k in live}
records = {k:verify_record(here.name,k,v,pins[k],bundles.get(k)) for k,v in closed.items()}
need(all(records.get(k)==v for k,v in prior['reports'].items()), 'earlier report changed')
failures = {}
for k, ref in bad.items():
    record = pinned(Path(ref['receipt']).read_bytes(), ref['receipt_sha256'])
    log = Path(ref['receipt']).parent/'command.log'
    need(digest(log.read_bytes())==record['evidence_files']['command.log'] and record['failure'], 'receipt')
    nonempty = [x for x in log.read_text().splitlines() if x.strip()]
    point = [x for x in nonempty if x.startswith('File "./') or x.startswith('Chars ')]
    failures[k] = dict(receipt_sha256=ref['receipt_sha256'], failure=record['failure'],
                       seconds=record['elapsed_seconds'], location=point[-1] if point else None)
print(json.dumps(dict(summary(closed), reports=records, failed=failures, blocked=sorted(blocked),
                      missing_reports=sorted(groups.keys()-closed.keys()), closed_commands=len(closed),
                      new=len(result['compiled_modules']),verified=len(live),build=here.name),indent=2,sort_keys=True))
