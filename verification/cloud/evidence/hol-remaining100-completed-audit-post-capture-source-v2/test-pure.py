"""Fictional metadata and mocked-filesystem tests; never calls capture.main()."""
import ast,copy,hashlib,json,stat
from pathlib import Path,PurePosixPath
from types import SimpleNamespace
HERE=Path(__file__).resolve().parent
source=(HERE/'capture.py').read_bytes();ns={'__name__':'_source_only_capture','__file__':str(HERE/'capture.py')}
exec(compile(source,str(HERE/'capture.py'),'exec'),ns)
peer_source=(HERE/'actual-peer-contract.py').read_bytes();peer={'__name__':'_source_only_peer'}
exec(compile(peer_source,'<actual-peer-contract>','exec'),peer)
checks=[]
def test(name,good,call):
 try:call()
 except Exception as error:
  if good:raise AssertionError(name+': '+str(error)) from error
  checks.append({'name':name,'expected':'refused','passed':True})
 else:
  if not good:raise AssertionError(name+': accepted negative fixture')
  checks.append({'name':name,'expected':'accepted','passed':True})
def change(obj,fn):
 obj=copy.deepcopy(obj);fn(obj);return obj
h='a'*64
for data in (b'{"a":1,"a":2}',b'NaN',b'1e999',b'\xff'):
 test('strict JSON '+repr(data),False,lambda data=data:ns['strict_json'](data))
test('strict plain JSON',True,lambda:ns['strict_json'](b'{"a":1}'))
for p in ('/etc/passwd','relative','/workspace/.proof-native','/workspace/.proof-native/a/../b','/workspace//.proof-native/a'):
 test('canonical path '+p,False,lambda p=p:ns['path'](p))
source_ref={'path':str(ns['SOURCE']),'sha256':h};loader_ref={'path':str(ns['LOADER']),'sha256':'b'*64}
review_ref={'path':str(ns['VALIDATOR_REVIEW']),'sha256':ns['VALIDATOR_REVIEW_SHA']}
plan_ref={'path':str(ns['PLAN']),'sha256':'c'*64}
pins={r['path']:r['sha256'] for r in (source_ref,loader_ref,review_ref,{'path':str(ns['VALIDATOR']),'sha256':ns['VALIDATOR_SHA']})}
plan={'schema':'hol_completed_audit_post_capture_plan_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:00Z',
 'capsule':{'schema':'hol_remaining100_completed_audit_post_inputs_v1','refs':{'root_evidence_observation':None},'expected_outer_argv':None},
 'input_refs':pins,'source_review':review_ref,'capture_directory':str(ns['OUT']),'expected_membership':{},'scope':ns['SCOPE'],
 'proof_acceptance':False,'full_port_complete':False}
review={'schema':'hol_completed_audit_post_capture_plan_root_review_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:01Z',
 'plan':plan_ref,'validator_source_review':review_ref,'helper_source':source_ref,'loader_source':loader_ref,
 'checked_files':{**pins,plan_ref['path']:plan_ref['sha256']},'source_review_passed':True,'blocking_findings':[],
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def bind(p=plan,r=review):return ns['check_binding'](p,r,plan_ref,source_ref,loader_ref)
test('finite reviewed binding',True,bind)
for name,fn in {
 'extra plan':lambda x:x.update(extra=True),'wrong authority':lambda x:x.update(issuer='peer'),
 'wrong output':lambda x:x.update(capture_directory='/workspace/other'),'broad scope':lambda x:x.update(scope='compiler'),
 'proof flag':lambda x:x.update(proof_acceptance=True),'port flag':lambda x:x.update(full_port_complete=True),
 'changed source review':lambda x:x['source_review'].update(sha256='d'*64),
 'empty input map':lambda x:x.update(input_refs={}),
 'prefilled observation':lambda x:x['capsule']['refs'].update(root_evidence_observation={'path':'/fictional','sha256':h}),
 'omitted validator':lambda x:x['input_refs'].pop(str(ns['VALIDATOR'])),
}.items():test(name,False,lambda fn=fn:bind(change(plan,fn),review))
for name,fn in {
 'unreviewed plan':lambda x:x.update(source_review_passed=False),'review blocker':lambda x:x.update(blocking_findings=['x']),
 'authority grant':lambda x:x.update(execution_authorization=True),'omitted finite pin':lambda x:x['checked_files'].pop(str(ns['SOURCE'])),
 'extra reviewed pin':lambda x:x['checked_files'].update({'/workspace/.proof-native/extra':h}),
 'wrong helper':lambda x:x['helper_source'].update(sha256='f'*64),
 'wrong plan descriptor':lambda x:x['plan'].update(sha256='f'*64),
 'review before plan':lambda x:x.update(recorded_utc='2029-01-01T00:00:00Z'),
}.items():test(name,False,lambda fn=fn:bind(plan,change(review,fn)))

# V2 permits one exact out-of-tree interpreter descriptor, never an /opt subtree.
python_ref={'path':str(ns['SELECTED_PYTHON']),'sha256':ns['SELECTED_PYTHON_SHA']}
test('V2 exact interpreter descriptor',True,lambda:ns['descriptor'](python_ref))
python_plan=copy.deepcopy(plan);python_plan['input_refs'][python_ref['path']]=python_ref['sha256']
python_review=copy.deepcopy(review);python_review['checked_files'][python_ref['path']]=python_ref['sha256']
test('V2 exact interpreter included in reviewed finite plan',True,lambda:bind(python_plan,python_review))
for name,ref in {
 'wrong interpreter digest':{'path':python_ref['path'],'sha256':'0'*64},
 'nearby interpreter path':{'path':python_ref['path']+'-other','sha256':python_ref['sha256']},
 'different opt binary':{'path':'/opt/other/python3.12','sha256':python_ref['sha256']},
 'parent alias path':{'path':str(ns['SELECTED_PYTHON'].parent)+'/../bin/python3.12','sha256':python_ref['sha256']},
 'other selected runtime file':{'path':str(ns['SELECTED_PYTHON'].parent)+'/python3.11','sha256':python_ref['sha256']},
}.items():test('V2 '+name,False,lambda ref=ref:ns['descriptor'](ref))
wrong_python_plan=copy.deepcopy(python_plan);wrong_python_plan['input_refs'][python_ref['path']]='0'*64
wrong_python_review=copy.deepcopy(python_review);wrong_python_review['checked_files'][python_ref['path']]='0'*64
test('V2 reviewed wrong interpreter hash still refuses',False,lambda:bind(wrong_python_plan,wrong_python_review))
test('V2 interpreter omitted from reviewed map',False,lambda:bind(python_plan,review))
# No real file/syscall is used below: every Path and OS operation is mocked.
leaf='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional-capture-fixture.json'
data=b'{"fictional":true}\n'
nodes={};fds={};counter=[0]
def st(name,mode=stat.S_IFDIR|0o755,size=0,nlink=2):
 return SimpleNamespace(st_dev=1,st_ino=int(hashlib.sha256(name.encode()).hexdigest()[:8],16),st_mode=mode,
  st_nlink=nlink,st_size=size,st_mtime_ns=100,st_ctime_ns=200)
nodes[leaf]=st(leaf,stat.S_IFREG|0o644,len(data),1)
class FakePath:
 def __init__(self,value):self.value=PurePosixPath(str(value))
 def __str__(self):return str(self.value)
 def __eq__(self,other):return str(self)==str(other)
 def __hash__(self):return hash(str(self))
 @property
 def parts(self):return self.value.parts
 @property
 def parents(self):return tuple(FakePath(x) for x in self.value.parents)
 def lstat(self):return nodes.get(str(self),st(str(self)))
 def resolve(self,strict=True):return self
 def is_relative_to(self,root):return self.value.is_relative_to(str(root))
 def __truediv__(self,other):return FakePath(self.value/str(other))
 @property
 def parent(self):return FakePath(self.value.parent)
 @property
 def name(self):return self.value.name
class FakeOS:
 O_RDONLY=0;O_NONBLOCK=1;O_NOFOLLOW=2
 @staticmethod
 def open(path,flags):
  assert flags==3;counter[0]+=1;fds[counter[0]]=[str(path),0];return counter[0]
 @staticmethod
 def fstat(fd):return nodes[fds[fd][0]]
 @staticmethod
 def read(fd,size):
  row=fds[fd];block=data[row[1]:row[1]+size];row[1]+=len(block);return block
 @staticmethod
 def close(fd):del fds[fd]
ns['Path']=FakePath;ns['os']=FakeOS
allowed={leaf:hashlib.sha256(data).hexdigest()}
capture=ns['FiniteCapture'](allowed)
test('mocked exact finite read',True,lambda:ns['require'](capture.read(leaf)==data,'wrong bytes'))
test('mocked complete stable finish',True,lambda:ns['require'](capture.finish()[leaf]['before']==capture.finish()[leaf]['after'],'unstable'))
test('undeclared read',False,lambda:capture.read(leaf+'.extra'))
test('wrong byte hash',False,lambda:ns['FiniteCapture']({leaf:'0'*64}).read(leaf))
test('incomplete finite closure',False,lambda:ns['FiniteCapture'](allowed).finish())
for name,field,value in [('multiple hard links','st_nlink',2),('symlink leaf','st_mode',stat.S_IFLNK|0o777),
                         ('oversized leaf','st_size',ns['MAX_FILE_BYTES']+1),('changed inode','st_ino',123)]:
 old=getattr(nodes[leaf],field);setattr(nodes[leaf],field,value)
 test(name,False,lambda:capture.read(leaf));setattr(nodes[leaf],field,old)
oldtotal=ns['MAX_TOTAL_BYTES'];ns['MAX_TOTAL_BYTES']=1
test('aggregate cap before allocation',False,lambda:ns['FiniteCapture'](allowed).read(leaf));ns['MAX_TOTAL_BYTES']=oldtotal

refs={k:{'path':'/fictional/'+k,'sha256':hashlib.sha256(k.encode()).hexdigest()} for k in peer['REF_KEYS']}
required={v['path']:v['sha256'] for v in refs.values()}
r={'schema':'hol_completed_audit_independent_actual_terminal_review_v1','reviewer':'independent-fictional-peer',
 'recorded_utc':'2030-01-01T00:00:03Z','scope':peer['SCOPE'],'actual_review_passed':True,'blocking_findings':[],
 'checked_files':required,**refs,'full_report_verified':True,'full106_receipt_anchors_verified':True,
 'complete_tool_output_verified':True,'original_transport_gap_preserved':True,'original_tool_terminal_collected':False,
 'original_parent_exit_reobserved':False,'new_audit_tool_terminal_collected':True,'new_audit_tool_exit_code':0,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
def vp(value):return peer['validate_actual_peer'](value,refs,required,'2030-01-01T00:00:02Z')
test('exact27 independent actual-peer shape',True,lambda:vp(r))
for key in peer['KEYS']:
 test('missing actual-peer '+key,False,lambda key=key:vp(change(r,lambda x:x.pop(key))))
for key in ('original_tool_terminal_collected','original_parent_exit_reobserved','compiler_launch_authorized','proof_acceptance','full_port_complete'):
 test('forbidden actual-peer '+key,False,lambda key=key:vp(change(r,lambda x:x.update({key:True}))))
for key in ('actual_review_passed','full_report_verified','full106_receipt_anchors_verified','complete_tool_output_verified','original_transport_gap_preserved','new_audit_tool_terminal_collected'):
 test('missing actual-peer fact '+key,False,lambda key=key:vp(change(r,lambda x:x.update({key:False}))))
for name,fn in {'false zero exit':lambda x:x.update(new_audit_tool_exit_code=False),
 'root is not independent':lambda x:x.update(reviewer='root'),
 'peer predates capture':lambda x:x.update(recorded_utc='2030-01-01T00:00:01Z'),
 'incomplete actual pin map':lambda x:x.update(checked_files={}),
 'wrong report pin':lambda x:x['auditor_report'].update(sha256='f'*64)}.items():
 test(name,False,lambda fn=fn:vp(change(r,fn)))
# Explicit adapter only changes the schema discriminator, preserving every return.
c={'schema':'hol_completed_audit_post_capture_actual_tool_collection_v1','fictional':True}
seen=[]
test('capture collection explicit adapter',True,lambda:peer['validate_capture_collection'](c,['fictional'],{},lambda *x:seen.append(x)))
test('adapter retained payload',True,lambda:ns['require'](seen[0][0]=={'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','fictional':True},'adapter mutation'))

for label,content in [('capture',source),('peer',peer_source)]:
 tree=ast.parse(content)
 for forbidden in ('Popen','system','execv','fork','kill','walk','rglob'):
  test(label+' excludes '+forbidden,True,lambda forbidden=forbidden,tree=tree:ns['require'](not any(isinstance(n,ast.Call) and
    ((isinstance(n.func,ast.Name) and n.func.id==forbidden) or (isinstance(n.func,ast.Attribute) and n.func.attr==forbidden))
    for n in ast.walk(tree)),'forbidden runtime operation'))
test('loader exact helper hash',True,lambda:ns['require'](repr(hashlib.sha256(source).hexdigest()) in (HERE/'exact-buffer-loader.py').read_text(),'loader pin'))
print(json.dumps({'schema':'hol_completed_audit_post_capture_pure_tests_v2','status':'passed','case_count':len(checks),'checks':checks,
 'actual_capture_executed':False,'actual_post_validator_executed':False,'actual_metadata_read':False,
 'scope':'fictional pure field and mocked filesystem component tests only; no capture.main or real source helper I/O',
 'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
