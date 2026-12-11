"""Verify completed V4 driver source candidate; no production entrypoint executes."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent
g={'__name__':'_candidate_recipe_source','__file__':str(H/'build-source.py')}
exec(compile((H/'build-source.py').read_bytes(),str(H/'build-source.py'),'exec',dont_inherit=True,optimize=0),g)
checks=[];checked={}
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def raw(path,digest=None):
    path=Path(path);b=path.read_bytes();d=hashlib.sha256(b).hexdigest();check(digest is None or d==digest,'exact finite source metadata '+str(path));checked[str(path)]=d;return b
generation=json.loads(raw(H/'source-generation.json'));parameter_ref=generation['parameters']
params=json.loads(raw(parameter_ref['path'],parameter_ref['sha256']));refs=g['validate_parameters'](params)
baselines={name:raw(g['OLD']/name,d)for name,d in g['BASELINES'].items()}
metadata={}
for key,value in refs.items():
    b=raw(value['path'],value['sha256'])
    if key.endswith('_root')or key in ('binding','preparation_acceptance_contract'):metadata[key]=json.loads(b)
expected,conservation=g['render'](params,baselines,metadata)
check(generation['source_descriptors']==refs,'generation binds exact completed static descriptors')
for name,b in expected.items():check(raw(H/name,generation['files'][str(H/name)])==b,'actual generated source equals exact reviewed recipe '+name)
check(generation['source']==conservation['source'],'generation exact source descriptor')
ns={'__name__':'_boundary_driver_definitions_only','__file__':str(H/'review.py')}
exec(compile(expected['review.py'],str(H/'review.py'),'exec',dont_inherit=True,optimize=0),ns)
for p,d in ns['SOURCES'].values():raw(p,d)
for table in ('BOOTSTRAP_SOURCES','REQUIRED_CONTROL_PINS'):
    for p,d in ns[table].items():raw(p,d)
check(ns['SELF']==H/'review.py'and ns['CAPSULE']==g['CAPSULE']and ns['ROOT_REVIEW']==g['ROOT_REVIEW'],'exact driver source/capsule/rootreview route')
check(ns['OUT']==g['OUT']and ns['GATE']==g['DEST']/'root-one-shot-gate.json'and ns['ROOT_PREPARATION_ACCEPTANCE']==g['PREPARATION_ACCEPTANCE'],'exact new boundary/preparation/output routes')
check(ns['MIN_HEADROOM']==11*2**30,'unchanged11GiBheadroom')
command=json.loads(expected['command-template.json']);argv=command['argv']
loader=g['E']/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt'
loader_raw=raw(loader,'3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
check(argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c']and argv[4]==loader_raw.decode(),'exact isolated checked source loader')
check(len(argv)==9 and argv[5]==str(ns['SELF'])and argv[6]==argv[7]==conservation['source']['sha256']and argv[8]is None,'exact driver source hash handoff with late capsule hash')
for key in ('preparation_template','scan_template'):
    template=json.loads(raw(*ns['SOURCES'][key]));a=template['argv'];source='preparation'if key=='preparation_template'else'collector'
    check(len(a)==9 and a[4]==argv[4]and a[5]==str(ns['SOURCES'][source][0])and a[6]==a[7]==ns['SOURCES'][source][1]and a[8]is None,'exact authenticated subordinate source handoff '+key)
capsule=json.loads(expected['capsule-template.json'])
check(len(capsule)==20 and set(capsule)==set(ns['CAPSULE_FIELDS'].split()),'exact unchanged20fieldcapsule')
for key in ('root_source_review','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):check(capsule[key]['sha256']is None,'futureactualhash remainsunset '+key)
closure=json.loads(expected['writer-closure-requirements.json']);check(closure['required_writer_root_checked_files']==metadata['writer_root']['checked_files'],'complete writer root metadata context retained')
for p,d in closure['fixed_source_control_pins'].items():raw(p,d)
check(len(conservation['unchanged_definitions'])==22 and len(conservation['changed_assignments'])==8,'22unchangeddefinitions/eightglobals')
check([j['session_id']for j in metadata['binding']['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642],'source binding has allsevenjobs includingnull')
check(not g['CAPSULE'].exists()and not g['OUT'].exists(),'noactualcapsuleorboundaryoutputcreated')
print(json.dumps({'schema':'persistent_string_promotion_boundary_driver_v4_candidate_source_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':checked,'source':conservation['source'],'root_writer_context_map_dereferenced':False,'actual_payloads_read_or_prepare_capture_scan_gate_called':False,**g['FALSE']},sort_keys=True))
