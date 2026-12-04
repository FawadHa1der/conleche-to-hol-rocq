#!/usr/bin/env python3
"""Pure mocked guard tests. No launcher/helper/guard imports or actual runtime reads."""
import ast, copy, hashlib, io, json, math, os, re, stat, sys, types
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/run-persistent-string-promotion-guard-v6.py'
OUT=C/'evidence/persistent-string-promotion-guard-independent-v6/author-rerun'
blocked=[]
def no_actual_access(event,args):
    if event in ('open','os.listdir','os.scandir','os.mkdir','os.remove','os.rename','os.rmdir'):
        value=args[0]
        if isinstance(value,(str,bytes,os.PathLike)):
            path=Path(os.fsdecode(value))
            if not path.is_absolute()or not path.is_relative_to(C)or path.suffix in ('.gz','.tar','.vo','.so','.a'):
                blocked.append((event,str(path)));raise RuntimeError('pure test forbids actual path access')
    if event.startswith(('subprocess.','socket.','fcntl.'))or event in ('os.system','os.exec','os.fork','os.posix_spawn','os.kill','os.killpg'):
        blocked.append((event,'blocked'));raise RuntimeError('pure test forbids actual process or lock access')
sys.addaudithook(no_actual_access)
tree=ast.parse(SOURCE.read_text());nodes=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
base={'Path':Path,'hashlib':hashlib,'json':json,'math':math,'os':os,'re':re,'stat':stat,'sys':sys,'types':types}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<guard-definitions-only>','exec'),base)
cases=[]
def good(label,fn):fn();cases.append({'case':label,'accepted':True})
def bad(label,fn):
    try:fn()
    except (RuntimeError,ValueError,TypeError,KeyError,FileNotFoundError):cases.append({'case':label,'rejected':True});return
    raise AssertionError('invalid case accepted: '+label)
def repo_json(path):
    path=Path(path);assert path.is_relative_to(C)
    return json.loads(path.read_text())
known=repo_json(base['KNOWN']);plan=repo_json(base['PLAN']);review=repo_json(base['REVIEW'])
recipe=repo_json(plan['recipe']['path']);recipe_review=repo_json(plan['root_recipe_review']['path'])
concrete=repo_json(plan['concrete_recipe']['path'])
FLAGS={'proof_acceptance':False,'full_port_complete':False}
GATE=str(C/'evidence/SYNTHETIC-ONLY-694-root-gate.json');GATE_SHA='a'*64
def make_gate():
    return {'schema':'persistent_string_promotion_root_one_shot_schedule_v2','issuer':'root','one_shot':True,
      'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'plan':{'path':str(base['PLAN']),'sha256':base['PLAN_SHA']},
      'launcher':{'path':str(base['LAUNCHER']),'sha256':base['LAUNCHER_SHA']},'intervening_jobs':[
       {'session_id':42729,'receipt_refs':[{'path':row['path'],'sha256':row['sha256']}for row in known['command_receipts']],
        'all_command_receipts_listed':True,'actual_command_count':8,'unrecorded_child_group_identity':False,'root_precommand_diagnosis':None}],**FLAGS}
def receipts():return {row['path']:{**{key:copy.deepcopy(row[key])for key in ['command','leader','started_utc','finished_utc']},**FLAGS}for row in known['command_receipts']}
class FakeBound:
    def __init__(self,records=None):self.records=receipts()if records is None else records;self.reads=[]
    def descriptor(self,ref):self.reads.append(copy.deepcopy(ref));return self.records[ref['path']]
def check(gate=None,record=None,known_value=None):return base['lower_bound'](FakeBound(record),make_gate()if gate is None else gate,known if known_value is None else known_value)
good('known-eight-exact-metadata-accepted-as-lower-bound-only',check)
gate=make_gate();gate['intervening_jobs'][0]['receipt_refs'].append({'path':str(C/'evidence/SYNTHETIC-ninth.json'),'sha256':'b'*64});gate['intervening_jobs'][0]['actual_command_count']=9
good('additional-receipts-retained-for-outer-terminal-validation',lambda:check(gate))
for index in range(8):
    gate=make_gate();gate['intervening_jobs'][0]['receipt_refs'].pop(index);gate['intervening_jobs'][0]['actual_command_count']=7
    bad('omitted-known-receipt-%d'%index,lambda gate=gate:check(gate))
    for key in ['path','sha256']:
        gate=make_gate();gate['intervening_jobs'][0]['receipt_refs'][index][key]='substituted'
        bad('substituted-known-%d-%s'%(index,key),lambda gate=gate:check(gate))
    for key in ['command','leader','started_utc','finished_utc']:
        record=receipts();record[known['command_receipts'][index]['path']][key]='substituted'
        bad('changed-known-metadata-%d-%s'%(index,key),lambda record=record:check(record=record))
for field,value in [('session_id',True),('session_id',123),('receipt_refs',[]),('all_command_receipts_listed',False),
 ('actual_command_count',False),('actual_command_count',0),('actual_command_count',9),('unrecorded_child_group_identity',True),
 ('root_precommand_diagnosis',{'path':'/fake/refusal','sha256':'a'*64})]:
    gate=make_gate();gate['intervening_jobs'][0][field]=value
    bad('job-'+field+'-'+repr(value),lambda gate=gate:check(gate))
for field,value in [('schema','other'),('issuer','child'),('one_shot',False),('serial_slot_assigned',False),
 ('all_intervening_jobs_listed',False),('proof_acceptance',True),('full_port_complete',True),('intervening_jobs',[]),
 ('plan',{'path':str(base['PLAN']),'sha256':'b'*64}),('launcher',{'path':str(base['LAUNCHER']),'sha256':'b'*64})]:
    gate=make_gate();gate[field]=value;bad('gate-'+field,lambda gate=gate:check(gate))
for field,value in [('schema','other'),('session_id',False),('actual_recorded_commands_at_least',8.0),
 ('partial_observation_not_terminal_collection_or_complete_receipt_list',False),
 ('precommand_zero_receipt_description_incompatible_with_observed_history',False),('proof_acceptance',True),('full_port_complete',True),('command_receipts',[])]:
    value_known=copy.deepcopy(known);value_known[field]=value
    bad('lower-bound-'+field,lambda value_known=value_known:check(known_value=value_known))
gate=make_gate();gate['intervening_jobs']*=2;bad('duplicate-HOL42729-job',lambda:check(gate))
gate=make_gate();gate['intervening_jobs'][0]['receipt_refs'].append(copy.deepcopy(gate['intervening_jobs'][0]['receipt_refs'][0]));gate['intervening_jobs'][0]['actual_command_count']=9
bad('duplicate-known-receipt-with-matching-count',lambda:check(gate))
for raw in ['{"x":0,"x":1}','{"nested":{"x":1,"x":2}}','[NaN]','[Infinity]','[1e999]']:
    bad('strict-json-'+raw,lambda raw=raw:base['strict_json'](raw))

# Full main dispatch under fake filesystem, identity, hashes, imports and exec.
# Retained JSON metadata supplies schemas/maps; every original/generated source,
# interpreter and future receipt byte stream is synthetic and never opened.
files={};pins={}
def add(path,digest,data=None):
    path=str(path);payload=('SYNTHETIC SOURCE '+path).encode()if data is None else data
    if path in pins:assert pins[path]==digest,path
    pins[path]=digest;files[path]=payload
for path,digest in [(base['PYTHON'],base['PYTHON_SHA']),(base['LAUNCHER'],base['LAUNCHER_SHA'])]:add(path,digest)
for name,digest in base['HELPERS'].items():add(C/(name+'.py'),digest)
for path,digest in [(base['PLAN'],base['PLAN_SHA']),(base['REVIEW'],base['REVIEW_SHA']),(base['PEER'],base['PEER_SHA']),
 (base['ACTIVATION'],base['ACTIVATION_SHA']),(base['KNOWN'],base['KNOWN_SHA'])]:add(path,digest,Path(path).read_bytes())
for mapping in [plan['source_pins'],review['checked_files'],recipe_review['checked_files']]:
    for path,digest in mapping.items():
        if path not in files:add(path,digest)
for ref in [plan['recipe'],plan['independent_recipe_review'],plan['root_recipe_review'],plan['concrete_recipe']]:
    add(ref['path'],ref['sha256'],Path(ref['path']).read_bytes())
for path,digest in [(recipe['command_argv'][1],plan['driver_sha256']),
 (recipe['outer_request_expected']['plan'],recipe['plan_sha256']),
 (recipe['outer_request_expected']['source_pins'],recipe['source_pins_sha256']),
 (concrete['expected_request']['path'],plan['expected_request_sha256'])]:
    if path not in files:add(path,digest)
for row in known['command_receipts']:add(row['path'],row['sha256'],json.dumps(receipts()[row['path']],sort_keys=True).encode())
add(GATE,GATE_SHA,json.dumps(make_gate(),sort_keys=True).encode())
path_by_bytes={value:key for key,value in files.items()};assert len(path_by_bytes)==len(files)
def full_case(kind=None,target=None,override=None,override_value='DO_NOT_REPORT_THIS_VALUE'):
    reads=[];compiled=[];dispatch=[];stats={};fd={};changes=[];runtime_files=dict(files);flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0)
    if kind in ('isolated','ignore_environment','no_user_site'):setattr(flags,kind,0)
    if kind=='optimized':flags.optimize=1
    argv=['fake-guard',GATE,GATE_SHA]
    if kind=='missing-argument':argv.pop()
    if kind=='extra-argument':argv.append('x')
    if kind=='gate-relative':argv[1]='relative'
    if kind=='gate-outside':argv[1]='/tmp/outside'
    if kind=='gate-dotdot':argv[1]=str(C/'evidence')+'/x/../gate.json'
    if kind=='gate-double-slash':argv[1]=GATE.replace('/SYNTHETIC','//SYNTHETIC')
    if kind=='gate-bad-sha':argv[2]='bad'
    fake_sys=types.SimpleNamespace(flags=flags,dont_write_bytecode=kind!='bytecode-enabled',executable=str(base['PYTHON']),argv=argv,modules={})
    if kind=='preexisting-helper':fake_sys.modules['linux_job']=object()
    def file_stat(path):
        path=str(path);stats[path]=stats.get(path,0)+1
        regular=path in files
        mode=stat.S_IFREG|0o600 if regular else stat.S_IFDIR|0o700
        if kind=='special-file'and path==target:mode=stat.S_IFIFO
        if kind=='nondirectory-ancestor'and path==target:mode=stat.S_IFREG
        ino=abs(hash(path))%10**8
        if kind=='identity-change'and path==target and stats[path]>1:ino+=1
        if kind=='late-identity-change'and path==target and len(compiled)==0 and path in reads and stats[path]>4:ino+=1
        return types.SimpleNamespace(st_dev=1,st_ino=ino,st_mode=mode,st_nlink=2 if kind=='hardlink'and path==target else 1,
            st_size=len(files.get(path,b'')),st_mtime_ns=1,st_ctime_ns=1)
    class FakeFile(io.BytesIO):
        def __init__(self,path):self.path=path;super().__init__(runtime_files[path])
        def fileno(self):fd[100]=self.path;return 100
    class FakePath:
        def __init__(self,value):self.value=str(value);self.lexical=Path(self.value)
        def __str__(self):return self.value
        def __eq__(self,other):return str(self)==str(other)
        def __hash__(self):return hash(self.value)
        def __truediv__(self,value):return FakePath(self.lexical/value)
        def is_absolute(self):return self.lexical.is_absolute()
        def is_relative_to(self,parent):return self.lexical.is_relative_to(Path(str(parent)))
        @property
        def parts(self):return self.lexical.parts
        @property
        def parents(self):return [FakePath(p)for p in self.lexical.parents]
        def resolve(self,strict=True):return FakePath('/alias')if kind=='alias'and self.value==target else self
        def is_symlink(self):return kind=='alias'and self.value==target
        def lstat(self):return file_stat(self.value)
        def open(self,mode):
            assert mode=='rb';reads.append(self.value)
            if self.value not in files:raise FileNotFoundError('synthetic missing path')
            return FakeFile(self.value)
    class FakeHash:
        def __init__(self):self.data=bytearray()
        def update(self,value):self.data.extend(value)
        def hexdigest(self):
            path=path_by_bytes[bytes(self.data)]
            return '0'*64 if kind=='corrupt-bytes'and path==target else pins[path]
    def compile_fake(content,path,mode,**kwargs):
        assert content==files[path] and mode=='exec'and kwargs=={'dont_inherit':True,'optimize':0}
        # Every pinned source and eight known receipts must precede any exec.
        assert set(files)<=set(reads)
        if kind=='source-changes-after-read'and not compiled:
            for name in [str(base['LAUNCHER']),*[str(C/(key+'.py'))for key in base['HELPERS']]]:
                runtime_files[name]=b'CHANGED AFTER BIND; MUST NEVER EXECUTE';changes.append(name)
        compiled.append((content,path));return (content,path)
    def exec_fake(code,scope):
        assert code==compiled[-1]
        content,path=code;dispatch.append(path)
        if path==str(base['LAUNCHER']):
            assert scope['__name__']=='__main__'and scope['__file__']==path
            assert set(fake_sys.modules)==set(base['HELPERS'])
            for name in base['HELPERS']:assert fake_sys.modules[name].checked_buffer==files[str(C/(name+'.py'))]
        else:scope['checked_buffer']=content
    local=dict(base);local.update(Path=FakePath,sys=fake_sys,os=types.SimpleNamespace(environ={}if override is None else{override:override_value},fstat=lambda value:file_stat(fd[value])),
        hashlib=types.SimpleNamespace(sha256=FakeHash),compile=compile_fake,exec=exec_fake)
    # Recreate constants and functions in the fake namespace so Path constants
    # and every function global consistently refer only to mocked APIs.
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fake-full-guard>','exec'),local)
    try:local['main']()
    except (RuntimeError,ValueError,TypeError,KeyError,FileNotFoundError)as error:
        assert not compiled and not dispatch
        assert 'DO_NOT_REPORT_THIS_VALUE'not in str(error)
        raise
    assert kind in (None,'source-changes-after-read')and (override is None or override_value=='')
    assert dispatch==[str(C/(name+'.py'))for name in base['HELPERS']]+[str(base['LAUNCHER'])]
    assert fake_sys.argv==[str(base['LAUNCHER']),'--root-scheduling-gate',GATE,'--root-scheduling-gate-sha256',GATE_SHA]
    if kind=='source-changes-after-read':assert len(changes)==3
good('full-guard-all-source-pins-before-same-buffer-dispatch',full_case)
good('checked-buffer-identity-used-for-all-three-execs',lambda:full_case('source-changes-after-read'))
good('inactive-empty-runtime-override-permitted',lambda:full_case(override='PYTHONPATH',override_value=''))
for kind in ['isolated','ignore_environment','no_user_site','optimized','bytecode-enabled','missing-argument','extra-argument',
 'gate-relative','gate-outside','gate-dotdot','gate-double-slash','gate-bad-sha','preexisting-helper']:
    bad('full-'+kind,lambda kind=kind:full_case(kind))
for name in ['PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','LD_PRELOAD','DYLD_INSERT_LIBRARIES']:
    bad('active-override-'+name,lambda name=name:full_case(override=name))
targets=[str(base[key])for key in ['PYTHON','LAUNCHER','PLAN','REVIEW','PEER','ACTIVATION','KNOWN']]+[str(C/(name+'.py'))for name in base['HELPERS']]+[GATE,
 plan['recipe']['path'],plan['root_recipe_review']['path'],recipe['command_argv'][1],recipe['outer_request_expected']['plan'],
 recipe['outer_request_expected']['source_pins'],concrete['expected_request']['path'],known['command_receipts'][0]['path']]
for target in targets:
    for kind in ['corrupt-bytes','alias','hardlink','special-file','identity-change']:
        bad('full-'+kind+'-'+target,lambda kind=kind,target=target:full_case(kind,target))
for target in [str(C/'evidence'),str(C.parent),'/workspace']:
    for kind in ['alias','nondirectory-ancestor']:
        bad('parent-'+kind+'-'+target,lambda kind=kind,target=target:full_case(kind,target))
for target in [str(base['LAUNCHER']),str(base['PLAN']),GATE,known['command_receipts'][0]['path']]:
    bad('final-revalidation-'+target,lambda target=target:full_case('late-identity-change',target))
for target in [path for path in recipe_review['checked_files']if path.startswith('/workspace/.proof-native/linux-generated/')]:
    bad('generated-source-pin-fake-corruption-'+target,lambda target=target:full_case('corrupt-bytes',target))
assert not blocked
assert not OUT.exists();OUT.mkdir(parents=True)
result={'schema':'persistent_string_promotion_exact_buffer_guard_pure_v6','guard_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
 'harness_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'cases':cases,
 'positive':sum(row.get('accepted',False)for row in cases),'negative':sum(row.get('rejected',False)for row in cases),
 'synthetic_full_main_file_count':len(files),'hashes_and_runtime_files_explicitly_faked':True,
 'real_file_process_and_lock_blockers_active':True,'prohibited_access_attempts':blocked,
 'actual_guard_launcher_helper_import_or_dispatch':False,'actual_original_receipt_generated_source_python_prefix_archive_process_resource_or_lock_read':False,
 'actual_job_started':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with(OUT/'result.json').open('x')as stream:json.dump(result,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({k:result[k]for k in ['positive','negative','synthetic_full_main_file_count','guard_sha256']}))
