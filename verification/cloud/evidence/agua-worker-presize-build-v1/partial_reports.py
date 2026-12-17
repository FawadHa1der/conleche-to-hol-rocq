"""Check all successful report groups independently of an incomplete compile."""
import sys

from presize_reports import (HERE, OLD, DIRECT, REPORT, CATALOGUE, COVERAGE, QUERIES,
                             BASE, additions, digest, encode, need, pinned, previous,
                             provisional, read, reports)
from rocq_joint_review import FLAGS

build = BASE / HERE.name
result = read(build / 'result.json')
origin, = read(HERE / 'check-origins.log')['origins']
need(result['status'] == 'failed' and result['compile_only'] is True and
     set(result['failed_modules']) == {DIRECT[2]} and
     set(result['blocked_modules']) == {DIRECT[3]} and
     origin['verified_successful_compiles'] == 6701 and origin['missing_success_markers'] == 2,
     'expected one failure and one blocked module')
provisional(result)
manifest = pinned((HERE / 'queries.json').read_bytes(), QUERIES)
more = additions(pinned((HERE / 'comparison.json').read_bytes(), CATALOGUE), manifest)
prior = pinned((HERE.parent / 'agua-worker-pins-build-v3/coverage.json').read_bytes(), COVERAGE)
provisional(prior)
groups = reports.roster()[1]
old, _ = previous.extend(groups, read(OLD / 'comparison.json')['groups'], read(OLD / 'queries.json'))
groups.update(old)
need(digest(encode(groups)) == prior['group_sha256'], 'prior roster')
groups.update({k:v for k,v in more.items() if k not in DIRECT[2:]})
pins = read(build / 'source-pins.json')
verified = {}
for name, names in groups.items():
    checked = reports.review(HERE.name, name, pins[name], [names])
    need(checked['closed'] == 1, 'missing answer')
    if name in prior['reports']:
        for key in ('source_sha256', 'receipt_sha256', 'log_sha256'):
            need(prior['reports'][name][key] == checked[key], 'changed report')
    verified[name] = checked
report = reports.checked_report(build, manifest)
need(report['closed'] and report['names'] == 73 and
     report['receipt_sha256'] == verified[REPORT]['receipt_sha256'] and
     report['command_log_sha256'] == verified[REPORT]['log_sha256'] and
     verified[REPORT]['timings'] == [report['timing']], 'independent report mismatch')
unique = [q for group in groups.values() for q in group]
need(len(groups) == 18 and len(unique) == len(set(unique)) == 1693, 'name count')
sys.stdout.buffer.write(encode(dict(closed_commands=len(groups), distinct_names=len(unique),
                                    reports=verified, build=HERE.name, complete_compile=False,
                                    recursive_kernel_checked=False, **FLAGS)))
