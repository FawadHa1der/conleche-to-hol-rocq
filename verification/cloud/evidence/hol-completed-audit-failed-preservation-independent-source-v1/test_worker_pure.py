"""Independent AST-selected pure worker checks. Never executes main or file IO helpers."""
import ast
import copy
import decimal
import gzip
import hashlib
import io
import json
import math
import pathlib
import re
import stat
import sys
import tarfile
import zlib

ROOT=pathlib.Path(__file__).resolve().parents[4]
CLOUD=ROOT/'verification/cloud'
OUT=pathlib.Path(__file__).resolve().parent
worker=CLOUD/'evidence/preserve-hol-completed-audit-failure-v1.py'
assert len(sys.argv)==2
raw=worker.read_bytes();assert hashlib.sha256(raw).hexdigest()==sys.argv[1]
retained=CLOUD/'evidence/hol-completed-audit-failed-observation-v1'
observation=json.loads((retained/'observation.json').read_bytes())
inventory=json.loads((retained/'inventory.json').read_bytes())
tree=ast.parse(raw)
names={'need','same','strict_json','lexical','validate_inventory','directory_children','validate_plan',
       'check_member','complete_gzip','check_padding'}
constants={'ROOT','CLOUD','OBS_DIR','OBS','INV','PLAN','DEST','WORKER','ROOTS','BASE_PINS','STAT_KEYS','HEX','POLICY'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names or
       isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in constants for t in n.targets)]
assert {n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names
ns={'Path':pathlib.PurePosixPath,'re':re,'math':math,'json':json,'stat':stat,'decimal':decimal,'zlib':zlib}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'independent-pure-worker-functions','exec'),ns)
checks=[]
def positive(name,action):
    action();checks.append({'name':name,'expected':'pass','passed':True})
def negative(name,action):
    try:action()
    except (RuntimeError,ValueError,KeyError,TypeError,AttributeError,zlib.error):
        checks.append({'name':name,'expected':'refusal','passed':True});return
    raise AssertionError('negative case accepted: '+name)
def inv_change(change):
    a,b=copy.deepcopy(inventory),copy.deepcopy(observation);change(a,b);ns['validate_inventory'](a,b)
positive('root_frozen819_metadata',lambda:ns['validate_inventory'](inventory,observation))
positive('directory_children_are_five_finite_directories',lambda: ns['need'](len(ns['directory_children'](inventory))==5,'directory count'))
positive('strict_finite_JSON',lambda:ns['need'](ns['same'](ns['strict_json']('{"x":[1,false,null,0.1]}'),{'x':[1,False,None,0.1]}),'JSON'))
for path in ['/synthetic/.env','/synthetic/x.env','/synthetic/.env/file','relative/file','/synthetic/../outside','/synthetic//file','/synthetic/./file']:
    negative('lexical_'+path,lambda path=path:ns['lexical'](path))
for raw_json in ['{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":1e999}']:
    negative('strict_JSON_'+raw_json,lambda raw_json=raw_json:ns['strict_json'](raw_json))
filekey=next(k for k,v in inventory.items() if v['kind']=='file')
for field,value in [('nlink',2),('size',True),('mode',stat.S_IFLNK|0o644),('sha256','g'*64),('kind','symlink')]:
    negative('inventory_'+field,lambda field=field,value=value:inv_change(lambda a,b:a[filekey].update({field:value})))
negative('inventory_omitted_member',lambda:inv_change(lambda a,b:a.pop(filekey)))
negative('inventory_root_changed',lambda:inv_change(lambda a,b:b['roots'].update(outer='/synthetic/other')))
negative('inventory_control_omitted',lambda:inv_change(lambda a,b:b['controls'].pop()))
negative('inventory_unknown_row_field',lambda:inv_change(lambda a,b:a[filekey].update(extra=0)))
negative('inventory_archive_name_changed',lambda:inv_change(lambda a,b:a.__setitem__('wrong',a.pop(filekey))))
for field,value in [('auditor_reached',True),('original42729_terminal_still_lost',False),
                    ('new82422_terminal_collected',False),('tool_exit_code',0),('tool_exit_code',True),
                    ('actual_command_count',True),('declared_input_count',793),('session_id',42729),
                    ('whole_generation_preservation_complete',True),('usable_as_origin',True),
                    ('proof_acceptance',True),('full_port_complete',True)]:
    negative('observation_'+field+'_'+str(value),lambda field=field,value=value:inv_change(lambda a,b:b.update({field:value})))
plan={'schema':'hol_completed_audit_failure_preservation_controls_v1',
      'extra_controls':dict(ns['BASE_PINS'],**{str(ns['WORKER']):'a'*64}),
      'destination':str(ns['DEST']),'policy':copy.deepcopy(ns['POLICY']),
      'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
positive('bounded_inert_source_control_plan',lambda:ns['validate_plan'](plan))
def plan_change(change):
    p=copy.deepcopy(plan);change(p);ns['validate_plan'](p)
for field,value in [('rss_cap_bytes',3*2**30),('timeout_seconds',600),('reserve_bytes',6*2**30),
                    ('sampling_seconds',1),('lock','/synthetic/other.lock')]:
    negative('policy_'+field,lambda field=field,value=value:plan_change(lambda p:p['policy'].update({field:value})))
for field in ['execution_authorization','proof_acceptance','full_port_complete']:
    negative('plan_'+field,lambda field=field:plan_change(lambda p:p.update({field:True})))
negative('self_hashing_plan',lambda:plan_change(lambda p:p['extra_controls'].update({str(ns['PLAN']):'a'*64})))
negative('omitted_worker_source',lambda:plan_change(lambda p:p['extra_controls'].pop(str(ns['WORKER']))))
negative('outside_repository_source_control',lambda:plan_change(lambda p:p['extra_controls'].update({'/synthetic/outside':'a'*64})))

payload=b'synthetic memory bytes only'
expected={'kind':'file','mode':stat.S_IFREG|0o644,'uid':1000,'gid':1000,'size':len(payload),
          'mtime_ns':1700000000123456789,'sha256':hashlib.sha256(payload).hexdigest()}
member=tarfile.TarInfo('synthetic');member.mode=0o644;member.uid=member.gid=1000;member.size=len(payload)
member.pax_headers={'mtime':'1700000000.123456789'}
positive('synthetic_member_identity',lambda:ns['check_member'](member,expected,expected['sha256']))
def member_change(change):
    m=copy.deepcopy(member);change(m);ns['check_member'](m,expected,expected['sha256'])
for field,value in [('mode',0o600),('uid',999),('gid',999),('size',0),('linkname','elsewhere'),('type',tarfile.SYMTYPE)]:
    negative('member_'+field,lambda field=field,value=value:member_change(lambda m:setattr(m,field,value)))
negative('member_payload_changed',lambda:ns['check_member'](member,expected,'0'*64))
negative('member_mtime_changed',lambda:member_change(lambda m:m.pax_headers.update(mtime='1700000000')))
negative('member_unknown_PAX',lambda:member_change(lambda m:m.pax_headers.update(comment='unreviewed')))
class MemoryOnly:
    def __init__(self,data):self.data=data
    def open(self,mode):assert mode=='rb';return io.BytesIO(self.data)
compressed=gzip.compress(payload,mtime=0)
positive('synthetic_single_gzip_complete',lambda:ns['need'](ns['complete_gzip'](MemoryOnly(compressed))==(len(payload),payload),'gzip'))
for name,data in [('truncated',compressed[:-1]),('extra_member',compressed+compressed),('trailing_bytes',compressed+b'x'),
                  ('corrupt_CRC',compressed[:-8]+bytes([compressed[-8]^1])+compressed[-7:]),('empty',b'')]:
    negative('gzip_'+name,lambda data=data:ns['complete_gzip'](MemoryOnly(data)))
positive('complete_tar_end_padding',lambda:ns['need'](ns['check_padding'](10240,bytes(10240),1024)==9216,'padding'))
for name,total,tail,end in [('missing_end',10240,bytes(10240),10240),('nonzero',10240,bytes(10239)+b'x',1024),
                          ('too_long',20480,bytes(20480),0),('nonrecord_multiple',10241,bytes(10241),1024)]:
    negative('padding_'+name,lambda total=total,tail=tail,end=end:ns['check_padding'](total,tail,end))
assert worker.read_bytes()==raw
report={'schema':'failed_audit_preserver_independent_pure_tests_v1','status':'pure_source_checks_passed',
 'worker_sha256':hashlib.sha256(raw).hexdigest(),'AST_selected_functions':sorted(names),
 'positives':sum(c['expected']=='pass' for c in checks),'negatives':sum(c['expected']=='refusal' for c in checks),
 'checks':checks,'actual_main_or_file_IO_helpers_executed':False,'original_descriptor_paths_followed':False,
 'synthetic_gzip_only_in_memory':True,'actual_preservation_executed':False,'proof_acceptance':False,'full_port_complete':False}
with (OUT/'pure-worker-test-results.json').open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ['status','worker_sha256','positives','negatives','actual_preservation_executed']}))
