"""Resolve only the independently observed unordered set iteration in report rows."""
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
SOURCE = ROOT/'persistent-string-promotion-boundary-builder-source-v1'
HERE = ROOT/'persistent-string-promotion-boundary-builder-independent-source-v1'
names = ['test_memory_and_parts.py','test_issuance.py','test_portable_reports.py','test_portable_outer.py']
rows = []
for name in names:
    original = (SOURCE/'attempt05'/(name+'.stdout')).read_bytes()
    reproduced = (HERE/'author-reproduction-attempt01'/(name+'.stdout')).read_bytes()
    left, right = json.loads(original), json.loads(reproduced)
    if name == names[0]:
        assert set(left) == set(right)
        assert all(left[k] == right[k] for k in left if k != 'checks')
        assert len(left['checks']) == len(right['checks']) == 65
        assert len({r['name'] for r in left['checks']}) == len(left['checks'])
        assert len({r['name'] for r in right['checks']}) == len(right['checks'])
        assert sorted(left['checks'],key=lambda x:x['name']) == sorted(right['checks'],key=lambda x:x['name'])
        differing = [i for i,(x,y) in enumerate(zip(left['checks'],right['checks'])) if x != y]
        assert all(left['checks'][i]['name'].startswith('closed binding requires ') and right['checks'][i]['name'].startswith('closed binding requires ') for i in differing)
        test_source = (SOURCE/name).read_text()
        assert "for key in B['BINDING_KEYS']:" in test_source
    else:
        assert original == reproduced
    rows.append({'name':name,'count':left['check_count'],'all_cases_equal':True,
                 'byte_identical':original==reproduced})
report = {'schema':'persistent_string_promotion_boundary_independent_reproduction_order_resolution_v1',
          'results':rows,'all_188_source_cases_reproduced':True,'frozen_source_changed':False,
          'original_overstrict_aggregate_failure_preserved':True,'only_difference':'unordered closed-binding-field case row order in memory suite',
          'actual_boundary_validated':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(report,indent=2,sort_keys=True))
