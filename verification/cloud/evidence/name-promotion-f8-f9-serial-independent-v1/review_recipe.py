"""Independent frozen repository recipe and synthetic contract checks only."""
from pathlib import Path
from types import SimpleNamespace
import ast
import builtins
import contextlib
import copy
import hashlib
import io
import json
import math
import os
import re
import socket
import stat
import subprocess
import sys
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
A=C+'evidence/name-promotion-f8-f9-serial-source-v1/'
D=C+'evidence/name-promotion-f8-f9-serial-independent-v1/'
PINS={};CACHE={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/','verification/')) and str(Path(path))==path and '..' not in Path(path).parts
    assert Path(path).name!='.env' and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    ident=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1
    raw=p.read_bytes();assert ident(p.lstat())==ident(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(raw)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;CACHE[path]=raw;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def write(name,data):
    with(R/(D+name)).open('x')as f:json.dump(data,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
def selected(raw,names,ns):
    defs=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in defs}==set(names)
    exec(compile(ast.Module(body=defs,type_ignores=[]),'selected frozen pure definitions','exec'),ns)
def source_assignments(raw,names,ns):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in names]
    assert {n.targets[0].id for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'selected frozen pure constants','exec'),ns)

m=doc(A+'manifest.json','9e20e999e52ab335a47d58889349749fe37bd7e8f64d0fe1306b62003861b928')
assert len(m['files'])==16
for path,row in m['files'].items():read(path,row['sha256'],row['bytes'])
doc(A+'freeze.json','981b18269f67f61d8086c84eee85eaa45f70bf9a18793a112bf7794a38ea8ce3')
term=doc(C+'evidence/name-promotion-f8-f9-serial-source-terminal-v1.json','627bcd10f948d9363f0b62e3496e41b243981b347ce71137d0363ab32048da2e')
assert term['tool_result']['exit_code']==0
inputs=doc(A+'input-pins.json','aafabe69e9e5c6f4a3e8586709262408bd0a0a74563920f1b5db21792bf5b07b');assert len(inputs['files'])==926
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
recipe=doc(C+'name-promotion-f8-f9-serial-source-recipe-v1.json','dac6a90618a1cbb5757f5d068d5b1cbb5a6627a45bc3051a1a7e302b03719de0')
plan=doc(C+'name-promotion-f8-f9-linux-dependencies-v1.json','5027569a3a039915adba852a8a4426921cd92807f671588cca214c9a761a9d26')
pin_map=doc(C+'name-promotion-f8-f9-linux-source-pins-v1.json','64b584d06cadfe4fc760e1dfb771f1413220296b24e9d39bac0c7ff9ba38c8f0')
request=doc(A+'expected-request.json','761da2a0927c55756e9d63e287cffdcdbabec144fdb7dd280813d9ecdc0ad767')
census=doc(A+'source-census.json');prior=doc(C+'persistent-string-promotion-linux-dependencies-v4.json')
closure=doc(C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1/dependencies.json')
origin_record=doc(C+'evidence/persistent-string-promotion-launch-source-v4/original583-reuse-derivation.json')
prepare=read(A+'prepare_source.py','60bf3d711bdfa2dc9b52b4b524a5a1485aa6bbf05cb64a1d1a30a5b9629f8325')
for row in doc(A+'source-anchors.json')['anchors']:
    raw=read(row['path'],row['source_sha256']);span=b''.join(raw.splitlines(keepends=True)[row['start_line']-1:row['end_line']])
    assert hashlib.sha256(span).hexdigest()==row['span_sha256']
assert len(doc(A+'source-anchors.json')['anchors'])==11
mask_source=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/review_source.py',
 '38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70')
mask_ns={};selected(mask_source,{'mask'},mask_ns)
pattern=re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
assert plan['order']==closure['order'] and plan['targets']==closure['targets'] and set(plan['modules'])==set(closure['modules'])
generated=[]
for name,row in plan['modules'].items():
    assert row=={k:closure['modules'][name][k]for k in ('path','sha256','imports')}
    raw=read(row['path'],row['sha256']);text=mask_ns['mask'](raw.decode());deps=[]
    for match in pattern.finditer(text):
        if match[1]=='ConLeche':deps+=match[2].split()
    assert sorted(set(deps))==row['imports']
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',pattern.sub('',text))
    if not row['path'].startswith('rocq/'):
        assert row['path'].startswith(C+'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots/')
        generated.append(name)
assert sorted(generated)==['AguaCheckerSourceData','AguaCheckerSourcePart040','AguaCheckerSourcePart041','AguaCheckerSourcePart042']
assert pin_map=={n:row['sha256']for n,row in plan['modules'].items()}
assert len(plan['modules'])==899 and sum(len(r['imports'])for r in plan['modules'].values())==9082
assert len(prior['modules'])==694 and set(prior['modules'])<set(plan['modules'])
for n,row in prior['modules'].items():assert all(row[k]==plan['modules'][n][k]for k in ('sha256','imports'))
origin=origin_record['origin_candidate_metadata'];assert len(origin)==577
assert len(origin_record['excluded_original_modules'])==6 and not set(origin_record['excluded_original_modules'])&set(plan['modules'])
# Independent greatest dependency-closed compatible subset, rather than the producer's ordered insertion.
eligible={n for n,row in origin.items() if n in plan['modules'] and row['source_sha256']==plan['modules'][n]['sha256'] and set(row['imports'])==set(plan['modules'][n]['imports'])}
while True:
    reduced={n for n in eligible if set(plan['modules'][n]['imports'])<=eligible}
    if reduced==eligible:break
    eligible=reduced
fresh=[n for n in plan['order']if n not in eligible]
assert eligible==set(origin) and len(fresh)==322 and fresh==census['fresh322_in_order']
assert census['original583_source_candidates']==origin and census['additional205_rows']=={n:plan['modules'][n]for n in plan['order']if n not in prior['modules']}
assert census['exact694_subset_rows']=={n:plan['modules'][n]for n in plan['order']if n in prior['modules']}
assert recipe['prerequisites']==doc(A+'prerequisites.json')
assert len(recipe['prerequisites']['actual_anchors'])==22 and all(x is None for x in recipe['prerequisites']['actual_anchors'].values())
for key in ('ready','compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete','outer_launcher_created','serial_slot_assigned','fresh_paths_inspected_or_created'):assert recipe[key]is False
tool_meta=doc(A+'toolchain-metadata.json');ready=doc(C+'linux-toolchain-ready-v1.json');inventory=doc(C+'linux-full-toolchain-inventory-v1.json')
assert tool_meta['required_versions']==ready['required_versions'] and tool_meta['source_archives_sha256']==ready['source_archives_sha256']
assert tool_meta['historical_tool_hashes']=={n:inventory['sha256']['bin/'+n]for n in ('coqc','coqchk','coqdep','ocamlc')}
assert tool_meta['current_installation_or_python_observed']is False

helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/test_pure_models.py',
 'e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
guard={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,'subprocess':subprocess,'DENIED':[],'active':False}
selected(helper,{'deny','audit','pure'},guard);sys.addaudithook(guard['audit'])
CASES=[]
def check(name,ok,kind='positive'):
    assert ok,name;CASES.append({'case':name,'kind':kind,'passed':True})
def rejects(name,fn,*args):
    try:fn(*args)
    except (RuntimeError,ValueError,KeyError,TypeError,AssertionError):check(name,True,'refusal');return
    raise AssertionError('required refusal: '+name)
def cache_read(name,expected=None):
    assert name in CACHE,'unlisted source request '+name
    raw=CACHE[name]
    if expected is not None:assert hashlib.sha256(raw).hexdigest()==expected
    return raw
def fail(message):raise RuntimeError(message)
def lexical_path(value,audit=None):
    assert type(value)is str and value
    return Path(value)  # Deliberately no resolve, lstat, bind or other I/O.

with guard['pure']():
    # Reproduce exactly the author's 20 checks using only a selected prefix of
    # main ending before metadata/output generation, and a closed in-memory reader.
    author={'ROOT':R,'Path':Path,'PurePosixPath':type(Path('.')),'SimpleNamespace':SimpleNamespace,
            'ast':ast,'hashlib':hashlib,'json':json,'re':re,'pins':{p:{'bytes':r['bytes'],'sha256':r['sha256']}for p,r in PINS.items()},'read':cache_read}
    source_assignments(prepare,{'BASE','DOC','PLAN','PINS','RECIPE','REPORT','ROOT_REVIEW','DEPENDENCIES','OLD_PLAN','REUSE','V8','FLAGS','FROZEN'},author)
    selected(prepare,{'check','descriptor','encode','functions','assignments','expect_reject'},author)
    main=copy.deepcopy(next(n for n in ast.parse(prepare).body if isinstance(n,ast.FunctionDef) and n.name=='main'))
    end=next(i for i,n in enumerate(main.body)if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name)and x.id=='ready'for x in n.targets))
    main.name='pure_author_prefix';main.body=main.body[:end]+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
    tree=ast.fix_missing_locations(ast.Module(body=[main],type_ignores=[]));exec(compile(tree,'bounded author pure prefix with cached inputs','exec'),author)
    reproduced=author['pure_author_prefix']()
    check('all_twenty_author_pure_groups_reproduced',reproduced['checks']==20)
    check('exact_author_normalized_plan_and_pins',reproduced['plan']==plan and reproduced['source_pins']==pin_map)
    check('exact_author_argv_request_bytes',reproduced['argv']==recipe['command_argv'] and reproduced['request']==request and author['encode'](request)==CACHE[A+'expected-request.json'])
    check('independent_greatest_reuse_fixed_point',reproduced['reused']==eligible)
    check('fresh_policy_census',reproduced['fresh_policy']==census['fresh_policies'] and reproduced['policy_counts']=={'1073741824/45':3,'4294967296/300':319})
    validate=reproduced['pure']['validate_plan'];reuse=reproduced['pure']['select_reuse'];policies=reproduced['policy_ns'];contract=policies['resource_contract']()
    check('unchanged_exact_resource_contract',contract==recipe['resource_contract'])
    check('exact_dependency_kernel_reserve_limits',contract['dependency_policy']['rss_cap_bytes']==1<<30 and contract['dependency_policy']['timeout_seconds']==120 and contract['recursive_kernel_policy']['rss_cap_bytes']==4<<30 and contract['recursive_kernel_policy']['timeout_seconds']==3600 and contract['recursive_kernel_policy']['reserve_bytes']==7<<30)
    parser={'CLOUD':R/C,'partial':SimpleNamespace(PROFILE=policies['PROFILE'],resource_contract=lambda:contract),'path_arg':lexical_path,'fail':fail,'re':re,'math':math,'json':json}
    raw=CACHE[C+'review_rocq_extension_v3.py']
    source_assignments(raw,{'NUMERIC','PATHS','BASE_KEYS','FULL_KEYS','PARTIAL_KEYS'},parser)
    selected(raw,{'anchor','strict_json','false_flags','parse_launch_argv','validate_request','canonical_request'},parser)
    parsed=parser['parse_launch_argv'](recipe['command_argv'],True)
    parser['validate_request'](parsed,True,Path(request['build']),Path(request['prefix']))
    check('actual_auditor_pure_request_validation',author['encode'](parsed)==CACHE[A+'expected-request.json'])
    for field in parser['NUMERIC']:
        for value in (True,False,0,-1,float('nan'),float('inf'),request[field]+1):
            bad=copy.deepcopy(request);bad[field]=value
            rejects('request_numeric:'+field+':'+repr(value),parser['validate_request'],bad,True,Path(request['build']),Path(request['prefix']))
    for field in ('partial_result_sha256',):
        for value in ('A'*64,'0'*63,'g'*64,None,True):
            bad=copy.deepcopy(request);bad[field]=value
            rejects('request_anchor:'+repr(value),parser['validate_request'],bad,True,Path(request['build']),Path(request['prefix']))
    for mutation in (recipe['command_argv']+['--resume','yes'],recipe['command_argv']+['--build',request['build']],recipe['command_argv'][:-1],['/usr/bin/python3',*recipe['command_argv'][1:]],['python3','/different/rocq_extend_partial_v3.py',*recipe['command_argv'][2:]]):
        rejects('launch_argv_boundary:'+str(len(CASES)),parser['parse_launch_argv'],mutation,True)
    bad=copy.deepcopy(request);bad['resource_contract']['recursive_kernel_policy']['timeout_seconds']=7200
    rejects('resource_contract_escalation',parser['validate_request'],bad,True,Path(request['build']),Path(request['prefix']))
    for field in ('proof_acceptance','full_port_complete'):
        for value in (True,0,None,'false'):
            bad={k:False for k in ('proof_acceptance','full_port_complete')};bad[field]=value
            rejects('primitive_false:'+field+':'+repr(value),parser['false_flags'],bad)
    for value in ('{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":1e999}'):
        rejects('strict_json:'+value,parser['strict_json'],value)
    for kind in ('duplicate_order','missing_module','duplicate_import','unreachable_target','bad_sha','future_dependency','unsafe_name'):
        bad=copy.deepcopy(plan);root=plan['order'][0];tail=plan['order'][-1]
        if kind=='duplicate_order':bad['order'].append(root)
        elif kind=='missing_module':del bad['modules'][root]
        elif kind=='duplicate_import':
            target=next(n for n in bad['order']if bad['modules'][n]['imports']);bad['modules'][target]['imports']*=2
        elif kind=='unreachable_target':bad['targets']=[root]
        elif kind=='bad_sha':bad['modules'][root]['sha256']='A'*64
        elif kind=='future_dependency':bad['modules'][root]['imports']=[tail]
        else:
            bad['modules']['../Bad']=bad['modules'].pop(root);bad['order'][0]='../Bad'
        rejects('plan_boundary:'+kind,validate,bad)
    # Losing one reusable dependency must invalidate its dependent copy chain.
    victim=next(n for n in plan['order']if n in eligible and any(n in plan['modules'][m]['imports']for m in eligible))
    bad_origin=copy.deepcopy(origin);del bad_origin[victim]
    changed=reuse(bad_origin,plan);lost=set(eligible)-changed
    check('missing_origin_propagates_transitively',victim in lost and len(lost)>1 and all(set(plan['modules'][n]['imports'])<=changed for n in changed))
    for key in ('source_sha256','imports'):
        bad_origin=copy.deepcopy(origin);bad_origin[victim][key]='0'*64 if key=='source_sha256' else ['UnknownSynthetic']
        changed=reuse(bad_origin,plan);check('origin_mismatch_does_not_reuse:'+key,victim not in changed and all(set(plan['modules'][n]['imports'])<=changed for n in changed))
    for name,digest in policies['LINUX_PENDING_SOURCE_PINS'].items():
        check('exact_source_exception:'+name,policies['compile_policy'](name,digest)['rss_cap_bytes']==1<<30 and policies['compile_policy'](name,'0'*64)['rss_cap_bytes']==384<<20)
    ex=policies['EXCEPTION'];check('core_exception_exact_only',policies['compile_policy'](ex['module'],ex['source_sha256'])['rss_cap_bytes']==512<<20 and policies['compile_policy'](ex['module'],'0'*64)['rss_cap_bytes']==384<<20)
    check('all_actual_anchors_stay_null',all(v is None for v in recipe['prerequisites']['actual_anchors'].values()))
assert not guard['DENIED']
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
flags={'source_only':True,'operational_launcher_or_proof_tool_executed':False,'original_artifact_or_toolchain_access':False,
       'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write('review-results-v1.json',{'schema':'f8_f9_serial_independent_recipe_checks_v1','author_manifest_members':16,'author_input_pins':926,
 'source_modules':899,'import_edges':9082,'prior694_identical':True,'new205_rows':205,'original583_candidates':577,'fresh322':322,
 'four_retained_generated_snapshots':generated,'owner_anchors_rechecked':11,'author_pure_groups_reproduced':20,
 'independent_groups':len(CASES),'positive':sum(x['kind']=='positive'for x in CASES),'refusal':sum(x['kind']=='refusal'for x in CASES),
 'cases':CASES,'denied_operations':guard['DENIED'],'actual_anchors_null':22,
 'future_outer_current_origin_python_toolchain_and_admission_still_required':True,
 'parser_path_stub_is_lexical_not_actual_filesystem_validation':True,**flags})
write('retained-input-pins-v1.json',{'files':[PINS[p]for p in sorted(PINS)],**flags})
print(json.dumps({'independent_groups':len(CASES),'positive':sum(x['kind']=='positive'for x in CASES),
 'refusal':sum(x['kind']=='refusal'for x in CASES),'author_pure_groups_reproduced':20,'source_modules':899,
 'original583_candidates':577,'fresh_compiles':322,**flags},sort_keys=True))
