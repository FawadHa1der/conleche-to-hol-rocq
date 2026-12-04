from pathlib import Path
c=Path('/workspace/conleche-to-hol-rocq/verification/cloud');e=c/'evidence/persistent-string-promotion-launcher-source-review-v5'
old=(c/'evidence/persistent-string-promotion-launcher-source-review-v4/test-gates-v1.py').read_text().split('baselines = {}')[0]
old=old.replace("E = C / 'evidence/persistent-string-promotion-launcher-source-review-v4'","E = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'\nE4 = C / 'evidence/persistent-string-promotion-launcher-source-review-v4'")
old=old.replace('launch-persistent-string-promotion-actual-v4.py','launch-persistent-string-promotion-actual-v5.py').replace('persistent-string-promotion-launcher-candidate-v4.json','persistent-string-promotion-launcher-candidate-v5.json').replace('linux-persistent-string-promotion-v2','linux-persistent-string-promotion-v3')
old=old.replace('and n.name in selected',"and n.name not in ('main','preflight','load_helpers','fresh','save')")
old=old.replace("fixture_paths=read(E/'prefix-fixture-paths.json')","fixture_paths=read(E4/'prefix-fixture-paths.json')")
old += '''
ns.update(CLOUD=C,PLAN=PLAN,PLAN_SHA=sha(PLAN),__file__=str(P),LOG=Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log'),OUT=C/'evidence/persistent-string-promotion-actual-launch-v3')
fixture_paths_v2=read(E/'fixture-paths.json')
v2=plan['predecessors']['promotion694v2']
for path,digest in v2['failure_control_sha256'].items():
    local=Path(path) if str(path).startswith(str(C)) else Path(fixture_paths_v2[path])
    assert str(local).startswith(str(C)),str(local)
    assert sha(local)==digest,str(local)
    if path.endswith('.json'): records[path]=read(local)
for name in ('preservation_collection','metadata_copy_manifest'):
    d=v2[name];assert sha(Path(d['path']))==d['sha256'];records[d['path']]=read(Path(d['path']))
for name in ('hol18897','prefix28530','audit38403'):
    g=plan['predecessors'][name]
    for path,digest in g['pins'].items():
        local=Path(path);assert str(local).startswith(str(C));assert sha(local)==digest,str(local)
        if path.endswith('.json'):records[path]=read(local)
cases=[]
def good(label, fn):
    value=fn();cases.append({'case':label,'accepted':True});return value
baselines={}
for label,fn in [('native','failed_native'),('promotion694','failed_promotion'),('prefix1713','failed_prefix'),('promotion694v2','failed_promotion_v2')]:
    baselines[label]=good(label,lambda label=label,fn=fn:ns[fn](FakeSnapshot(),plan['predecessors'][label]))
good('preservation63652',lambda:ns['preserved_v2'](FakeSnapshot(),v2))
previous=good('all-collected-boundaries81',lambda:ns['predecessors'](FakeSnapshot(),plan))
good('exact-V3-recipe',lambda:ns['verify_recipe'](FakeSnapshot(),plan))
print(json.dumps({'baseline_cases':cases,'leaders':len(previous['leaders'])},indent=2))
'''
(e/'test-gates-v1.py').write_text(old)
