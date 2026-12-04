"""Source and retained metadata checks only; preserves every previous control."""
import ast
import difflib
import hashlib
import json
import os
from pathlib import Path
import sys

C=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('no process')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]))
        assert not any(p==q or p.startswith(q+'/')for q in ('/workspace/.proof-native','/proc')),p
sys.addaudithook(deny)
pins={}
def read(path):
    path=Path(path);assert path.is_relative_to(C.parent.parent)
    b=path.read_bytes();h=hashlib.sha256(b).hexdigest()
    assert str(path)not in pins or pins[str(path)]==h
    pins[str(path)]=h;return b
def js(path):return json.loads(read(path))
def write(path,value):
    with path.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
old=js(C/'remaining100-linux-plan-v2.json');new=js(C/'remaining100-linux-plan-v3.json')
allowed={'schema','status','correction_scope','build_dir','evidence_dir','launch_argv','recipe',
 'source_and_helper_pins','required_before_root_launch','toolchain_frame','preserved_v2',
 'outer_log','actual_current_toolchain_byte_authentication','actual_toolchain_byte_capture'}
assert all(old.get(k)==new.get(k)for k in old.keys()|new.keys()if k not in allowed)
assert old['required_before_root_launch']==new['required_before_root_launch'][:-1]
def rebase(v):
    if isinstance(v,str):return v.replace(old['build_dir'],new['build_dir']).replace(old['evidence_dir'],new['evidence_dir'])
    if isinstance(v,list):return [rebase(x)for x in v]
    if isinstance(v,dict):return {k:rebase(x)for k,x in v.items()}
    return v
assert rebase(old['recipe'])==new['recipe']and len(new['recipe'])==106
assert new['actual_current_toolchain_byte_authentication']is False
assert new['actual_toolchain_byte_capture']is None
for path,h in old['source_and_helper_pins'].items():
    assert new['source_and_helper_pins'][path]==h
for path,h in new['source_and_helper_pins'].items():assert hashlib.sha256(read(path)).hexdigest()==h
for path,h in new['preserved_v2'].items():
    if path=='diagnosis_manifest':path=C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/manifest.json'
    assert hashlib.sha256(read(path)).hexdigest()==h
functions=[]
for stem in ('hol_remaining100_evidence','rebuild_hol_remaining100','review_hol_remaining100','test_hol_remaining100'):
    before=read(C/(stem+'_v2.py')).decode();after=read(C/(stem+'_v3.py')).decode()
    with (OUT/(stem+'.diff')).open('x')as f:f.write(''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=stem+'_v2.py',tofile=stem+'_v3.py')))
    if stem=='hol_remaining100_evidence':
        def nodes(text):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
        a,b=nodes(before),nodes(after);assert a.keys()==b.keys()
        functions=[n for n in a if n!='predecessor'];assert all(a[n]==b[n]for n in functions)
        unchanged_prefix=before[before.index('def predecessor'):before.index("    prefix=Path(data['prefix'])")]
        assert unchanged_prefix==after[after.index('def predecessor'):after.index("    prefix=Path(data['prefix'])")]
contract=js(C/'remaining100-contract-v1.json')
assert len(contract['sources'])==100 and len(contract['exports'])==516 and len(contract['prior_math_units'])==242
for source in contract['sources']:assert hashlib.sha256(read(source['source'])).hexdigest()==source['source_sha256']
frame=js(C/'hol-remaining100-toolchain-frame-v1.json');inv=js(C/'linux-full-toolchain-inventory-v1.json')
assert set(frame['files'])==set(inv['sha256'])and len(frame['files'])==9733
assert len(frame['directories'])==202
assert sum(x['kind']=='symlink'for x in frame['files'].values())==5
assert all(row['sha256']==inv['sha256'][name]for name,row in frame['files'].items())
static=js(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/selected-static32-result.json')
assert pins[str(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/selected-static32-result.json')]==contract['pin_paths'][str(Path(contract['static32_build'])/'static32-result.json')]
prefix=Path(frame['prefix']);overlap={str(Path(p).relative_to(prefix)):h for p,h in static['inputs'].items()if Path(p).is_relative_to(prefix)and str(Path(p).relative_to(prefix))in inv['sha256']}
assert len(overlap)==2542 and all(inv['sha256'][n]==h for n,h in overlap.items())
def constants(name):
    return {n.targets[0].id:ast.literal_eval(n.value)for n in ast.parse(read(C/name)).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id.endswith('_SHA')}
producer=constants('rebuild_hol_remaining100_v3.py');auditor=constants('review_hol_remaining100_v3.py')
assert producer['PLAN_SHA']==auditor['PLAN_SHA']==pins[str(C/'remaining100-linux-plan-v3.json')]
assert auditor['PRODUCER_SHA']==pins[str(C/'rebuild_hol_remaining100_v3.py')]
for name in ('review_hol_remaining100_v3.py','hol_remaining100_toolchain_frame_v1.py','hol_remaining100_evidence_v3.py','hol_remaining100_snapshot_v2.py','hol_remaining100_contract_v1.py','hol_export_ownership_v1.py'):
    tree=ast.parse(read(C/name));imports=[n.module for n in ast.walk(tree)if isinstance(n,ast.ImportFrom)]+[a.name for n in ast.walk(tree)if isinstance(n,ast.Import)for a in n.names]
    assert not any('rebuild_'in str(x)or x in ('subprocess','linux_job','fcntl')for x in imports)
testlog=read(OUT/'pure-tests-run01.log').decode();testsummary=json.loads(testlog.strip().splitlines()[-1])
assert testsummary['tests_run']==97 and testsummary['errors']==testsummary['failures']==0 and not testsummary['blocked_actual_access_attempts']
for path,h in pins.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==h
write(OUT/'delta.json',{'schema':'hol_remaining100_source_v3_correction_delta','source_only':True,
 'plan_fields_changed':sorted(k for k in old.keys()|new.keys()if old.get(k)!=new.get(k)),
 'recipe_equal_except_fresh_paths':True,'same_command_count':106,'same_source_count':100,
 'same_exact_exports':516,'same_accepted_mathematical_origin':242,'resource_policy_unchanged':True,
 'all_old_source_helper_pins_preserved':True,'old_predecessor_acceptance_prefix_unchanged':True,
 'unchanged_evidence_functions':functions,'old_static_bytecheck_overlap':2542,
 'complete_installed_lexical_payloads':9733,'selected_current_regular_files':9728,
 'selected_current_aliases':5,'selected_current_directories':202,
 'current_prefix_payload_walk_or_read':False,'actual_producer_or_auditor':False,
 'proof_tools_executed':False,'proof_acceptance':False,'full_port_complete':False,
 'test_summary':testsummary,'input_pins':pins,'inputs_unchanged_after_checks':True})
print(json.dumps({'checked_input_files':len(pins),'tests':97,'delta_sha256':hashlib.sha256((OUT/'delta.json').read_bytes()).hexdigest()}))
