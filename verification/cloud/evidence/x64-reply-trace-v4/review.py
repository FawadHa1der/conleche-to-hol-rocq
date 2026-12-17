"""Independent check of the physical return compiler report. No kernel credit."""
from pathlib import Path
import json,sys
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]))
import rocq_joint_review as joint
from rocq_incremental import need
from rocq_report_extension import terminal, verify_record, source

record = joint.pinned((here.parent/'agua-worker-first-miss-build-v1'/'queries.json').read_bytes(),
                      '94ce5ce18723cd7352456f52262839f89c9c6238fd01433f74e3e81bbe08de3f')
selected = joint.project([here.name])
row, = selected.info['origins']
need(row['plan_sha256']=='8a824bda3a112d448c7218a88f51de1352736e76c3970afbd2449bedfb226d15', 'wrong diagnostic plan')
checked, _ = joint.compiler_pin(row)
key = record['report']
names = terminal(source(key))
need(checked['compile_only'] and len(selected.plan['modules']) == 1881 and
     len(selected.plan['targets']) == 6 and len(record['queries']) == record['files'] == 47 and
     len(names) == record['names'] == 406 and names == sum(record['queries'].values(), []),
     'unexpected roster')
for n in record['queries']:
    need(joint.digest(source(n)) == selected.plan['modules'][n]['sha256'], 'wrong source '+n)
verified = verify_record(here.name, key, names, record['report_sha256'], record)
print(json.dumps(dict(verified, closed_names=len(names), sources=record['files'],
                      result_sha256=checked['result'], recursive_kernel_checked=False,
                      **joint.FLAGS), indent=2))
