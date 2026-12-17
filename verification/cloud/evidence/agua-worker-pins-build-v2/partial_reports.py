"""Review successful groups independently of the failed pin subgraph."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'agua-worker-pins-build-v1'))
from pin_reports import BASE, DIRECT, read, reports
from rocq_joint_review import FLAGS, encode, need, pinned, provisional

build = BASE / here.name
result = read(build / 'result.json')
origin, = read(here / 'check-origins.log')['origins']
need(result['status'] == 'failed' and result['compile_only'] is True and
     set(result['failed_modules']) == {'X64PinNumericBytes'} and
     set(result['blocked_modules']) == {'X64PinNumericLoop','X64PinNumericStart',
                                        'X64DriverNumericPins','X64AlignedPinsAssumptions'} and
     origin['verified_successful_compiles'] == 6683 and origin['missing_success_markers'] == 5,
     'expected partial compiler result')
provisional(result)
comparison = pinned((here.parent/'agua-worker-pins-build-v1/comparison.json').read_bytes(),
                    'e42acfb411f5e7eb1911640805885b6bb42fc9f3e5e8a81342dea585d66fb3f3')
_, groups = reports.roster()
groups.update({key:comparison['groups'][key] for key in DIRECT})
pins = read(build/'source-pins.json')
verified = {}
for name, names in groups.items():
    checked = reports.review(here.name, name, pins[name], [names])
    need(checked['closed'] == 1, 'missing answer')
    verified[name] = checked
unique = [q for group in groups.values() for q in group]
need(len(groups) == 14 and len(unique) == len(set(unique)) == 1553, 'name count')
sys.stdout.buffer.write(encode(dict(closed_commands=14, distinct_names=1553,
                                    reports=verified, build=here.name, complete_compile=False,
                                    recursive_kernel_checked=False, **FLAGS)))
