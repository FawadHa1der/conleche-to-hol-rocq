"""Additional independent boundary checks; AST predicates and repository fixtures only."""
import ast,copy,datetime,hashlib,json,math,pathlib,re,types
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/persistent-string-promotion-launcher-independent-v4';A=C/'evidence/persistent-string-promotion-launcher-source-review-v4'
h=A/'test-gates-v1.py';source=h.read_text();prefix=source[:source.index('cases = []')]
# Inspected prefix only: repository fixture reads, AST-selected predicates, FakeSnapshot.
state={'__file__':str(h),'__name__':'independent_boundary_fixtures'};exec(compile(prefix,str(h),'exec'),state)
ns=state['ns'];records=state['records'];FakeSnapshot=state['FakeSnapshot'];plan=state['plan'];tree=ast.parse((C/'evidence/launch-persistent-string-promotion-actual-v4.py').read_text());guard=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='optimization_guard')
exec(compile(ast.Module(body=[guard],type_ignores=[]),'<optimization-source-only>','exec'),ns)
results=[]
def reject(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,RuntimeError):results.append({'case':name,'rejected':True});return
 raise RuntimeError('independent counterexample accepted: '+name)
ns['optimization_guard'](types.SimpleNamespace(optimize=0),{});results.append({'case':'unoptimized-explicit-fake-environment','accepted':True})
reject('optimized-interpreter',lambda:ns['optimization_guard'](types.SimpleNamespace(optimize=1),{}))
reject('PYTHONOPTIMIZE-zero-string-still-refused',lambda:ns['optimization_guard'](types.SimpleNamespace(optimize=0),{'PYTHONOPTIMIZE':'0'}))
reject('naive-timestamp',lambda:ns['timestamp']('2026-12-04T09:00:00'))
reject('nonUTC-timestamp',lambda:ns['timestamp']('2026-12-04T09:00:00+01:00'))
reject('nested-duplicate-JSON',lambda:ns['strict_json_loads']('{"a":{"x":1,"x":2}}'))
reject('nested-overflow-JSON',lambda:ns['strict_json_loads']('{"a":[-1e999]}'))
assert ns['same_json']({'value':[1]}, {'value':[True]}) is False and ns['same_json']({'value':[1]}, {'value':[1.0]}) is False
results.append({'case':'nested-bool-int-float-not-coerced','accepted':True})
for label in ['native','promotion694','prefix1713']:
 gate=plan['predecessors'][label];fn=ns[{'native':'failed_native','promotion694':'failed_promotion','prefix1713':'failed_prefix'}[label]]
 ap=gate.get('recorded_absence_path',gate.get('absence_path'));data=copy.deepcopy(records);absence=data[ap]
 absence['observations'][1]=copy.deepcopy(absence['observations'][0])
 reject(label+'-duplicate-historical-pid-with-valid-raw-row',lambda data=data,fn=fn,gate=gate:fn(FakeSnapshot(data),gate))
 data=copy.deepcopy(records);absence=data[ap]
 group=(absence['leaders'][0]['leader'] if label=='promotion694' else absence['leader'])['pgrp']
 row=absence['observations'][0];raw=row['raw_stat'];closing=raw.rfind(') ');fields=raw[closing+2:].split();fields[2]=str(group)
 row['raw_stat']=raw[:closing+2]+' '.join(fields);parsed=ns['parse_proc_stat'](row['raw_stat'],row['pid'])
 for key in row:row[key]=parsed[key]
 reject(label+'-synchronized-raw-structured-hidden-member',lambda data=data,fn=fn,gate=gate:fn(FakeSnapshot(data),gate))
# Root hash authority is the current map, including correct normalization of relative paths.
fake=FakeSnapshot();ns['verify_recipe'](fake,plan);root=records[plan['root_recipe_review']['path']]
for path,digest in root['checked_files'].items():
 p=pathlib.Path(path);assert (str(p if p.is_absolute() else R/p),digest) in fake.files
results.append({'case':'all1522-root-inputs-normalized-and-forwarded-with-pins','accepted':True})
recipe=records[plan['recipe']['path']];dep=json.loads(pathlib.Path(recipe['outer_request_expected']['plan']).read_text())
rootpins={str(pathlib.Path(p) if pathlib.Path(p).is_absolute() else R/p):d for p,d in root['checked_files'].items()}
for name,row in dep['modules'].items():
 p=pathlib.Path(row['path']);p=p if p.is_absolute() else R/p;assert rootpins[str(p)]==row['sha256']
results.append({'case':'all694-current-source-pins-covered-by-root-map','accepted':True})
# Every historical raw observation is exercised by the source parser and current receipt leader sets.
raw_count=0;group_count=0
for label in ['native','promotion694','prefix1713']:
 gate=plan['predecessors'][label];absence=records[gate.get('recorded_absence_path',gate.get('absence_path'))]
 raw_count+=len(absence['observations']);group_count+=len(absence['leaders']) if label=='promotion694' else 1
assert (raw_count,group_count)==(501,39)
results.append({'case':'independently-counted501-raw-observations39-leaders','accepted':True})
record={'schema':'persistent_string_promotion_outer_v4_independent_boundaries_v1','cases':results,'positive':sum('accepted' in r for r in results),'negative':sum('rejected' in r for r in results),'current_external_source_or_receipt_reads':False,'real_proc_scan':False,'launcher_preflight_or_main_executed':False,'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'additional-boundaries.json').open('x') as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'independent_positive':record['positive'],'independent_negative':record['negative'],'raw_count':raw_count,'groups':group_count}))
