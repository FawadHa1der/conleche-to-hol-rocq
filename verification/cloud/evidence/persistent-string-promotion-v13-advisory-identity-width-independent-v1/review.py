"""Independent advisory-width review. Fictional snapshots only, no production main."""
import ast,copy,hashlib,json,stat,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
A=E/'persistent-string-promotion-v13-advisory-identity-width-source-v1'
H=Path(__file__).parent;checked={};checks=[]
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def refusal(label,call):
 try:call()
 except (ValueError,TypeError,KeyError,AttributeError,OverflowError):checks.append(label);return
 raise AssertionError('unexpected acceptance: '+label)
def read(p,h=None):
 p=Path(p);raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest()
 ck('bounded source metadata '+p.name,len(raw)<=32*2**20)
 ck('source hash '+p.name,h is None or h==digest)
 ck('no conflicting source pin '+p.name,str(p)not in checked or checked[str(p)]==digest)
 checked[str(p)]=digest;return raw
def document(p,h=None):return json.loads(read(p,h))
manifest=document(A/'manifest.json','d8c9a8913aa76aed62a2cbf476b986ead50707d0a19c24bd9f6e8c26fa6d00fe')
freeze=document(A/'freeze.json','103101c6d34f72d6879d03427f927a6f75c25bdc6eb384119aa26a9b6f147738')
ck('19 selected source/metadata records',len(manifest['files'])==19)
for p,h in manifest['files'].items():read(p,h)
raw=read(A/'observe.py','87223ef03f0d5df5d85451586e2d919cd89ef433c52e8761aa1de0be97983758')
tree=ast.parse(raw);ns={'__name__':'_independent_fictional_width_source'}
exec(compile(raw,str(A/'observe.py'),'exec',dont_inherit=True,optimize=0),ns)
LF=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns');PF=('mode','dev','ino','nlink')
ck('exact nine leaf/four parent fields',ns['LEAF_FIELDS']==LF and ns['PARENT_FIELDS']==PF)
FALSE=set('physical_identity_or_current_absence_accepted current_payload_hashes_verified runtime_binding_or_history_issued complete_later_U_K_R_counted final_phase_budget_admitted execution_authorization proof_acceptance full_port_complete'.split())
ck('closed false authority vocabulary',set(ns['FALSE'])==FALSE and all(v is False for v in ns['FALSE'].values()))
def encoded(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def actual_shapes(pins,sizes,snapshots):
 paths=sorted(pins);parents=sorted({str(x)for p in paths for x in PurePosixPath(p).parents})
 leaves={p:{k:getattr(snapshots[p],'st_'+k)for k in LF}for p in paths}
 parent_values={p:{k:getattr(snapshots[p],'st_'+k)for k in PF}for p in parents}
 inventory={};journal=[];canonical={}
 for p in paths:
  ancestors={str(a):parent_values[str(a)]for a in PurePosixPath(p).parents};identity=leaves[p];sha=pins[p]
  inventory[p]={'path':p,'expected_sha256':sha,'identity':identity,'ancestors':ancestors}
  journal.append({'path':p,'expected_sha256':sha,'bytes_observed':sizes[p],'observed_sha256':sha,'completed':True,'identity':identity,'ancestors':ancestors,'error':None})
  canonical[p]={'path':p,'expected_sha256':sha,'bytes_observed':sizes[p],'observed_sha256':sha,'before_identity':identity,'opened_identity':identity,'after_fd_identity':identity,'after_identity':identity,'parents_before':ancestors,'parents_after':ancestors,'completed':True,'error':None,'cleanup_error':None}
 closure={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1','leaf_identities':leaves,'parent_identities':parent_values,'completed':True,'error':None,'leaf_count':len(paths),'parent_count':len(parents)}
 physical={'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1','file_count':len(paths),'total_bytes':sum(sizes.values()),'input_refs':pins,'leaf_identities':leaves,'parent_identities':parent_values,'first_reads':canonical,'second_reads':canonical,'final_identity_closure':closure,'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,'physical_canonical_identity_observed':True,'archive_decoded':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 return {'compact_pinmap_bytes':len(encoded(pins)),'compact_inventory_bytes':len(encoded(inventory)),'each_compact_jsonl_bytes':sum(len(encoded(row))for row in journal),'boundary_capture_shape_for_same_SC_paths_and_observed_widths':len(encoded(physical))}
fixture_count=0
for n,size_values in enumerate([(0,1,9),(10,99,100),(999,1000,999999),(268435456,3,42)]):
 for signed in (False,True):
  pins={'/one':'a'*64,'/deep/nested/quote"tab\t\né':'b'*64,'/deep/emoji-U0001f642':'c'*64};sizes=dict(zip(pins,size_values));paths=sorted(pins);parents=sorted({str(x)for p in paths for x in PurePosixPath(p).parents})
  snapshots={}
  for i,p in enumerate(parents):snapshots[p]=types.SimpleNamespace(st_mode=stat.S_IFDIR|0o751,st_dev=(2**64-1 if signed else 7),st_ino=10**i,st_nlink=2+i)
  for i,p in enumerate(paths):snapshots[p]=types.SimpleNamespace(st_mode=stat.S_IFREG|0o640,st_uid=2**32-1 if signed else 0,st_gid=i,st_dev=7,st_ino=2**64-1-i,st_nlink=1,st_size=sizes[p],st_mtime_ns=-(2**63)+i if signed else 0,st_ctime_ns=10**(i+1)-1)
  calls=[]
  def fictional_lstat(p):calls.append(p);return snapshots[p]
  widths=ns['collect_widths'](pins,sizes,fictional_lstat)
  ck('exact one sorted ancestor+leaf callset '+str(n)+str(signed),calls==parents+paths and len(calls)==len(set(calls)))
  ck('leaf vectors retain actual decimal widths '+str(n)+str(signed),widths['leaf_identity_decimal_widths']==[[len(str(getattr(snapshots[p],'st_'+k)))for k in LF]for p in paths])
  ck('ancestor vectors retain actual decimal widths '+str(n)+str(signed),widths['unique_ancestor_identity_decimal_widths']==[[len(str(getattr(snapshots[p],'st_'+k)))for k in PF]for p in parents])
  ck('own compact path ordering hash '+str(n)+str(signed),widths['sorted_leaf_paths_sha256']==hashlib.sha256(encoded(paths)).hexdigest() and widths['sorted_unique_ancestor_paths_sha256']==hashlib.sha256(encoded(parents)).hexdigest())
  lengths=ns['serializer_lengths_from_widths'](pins,sizes,widths);expected=actual_shapes(pins,sizes,snapshots)
  for key,value in expected.items():ck('actual signed/integer JSON equality '+str(n)+str(signed)+' '+key,lengths[key]==value)
  five=expected['compact_inventory_bytes']+2*expected['each_compact_jsonl_bytes']+2*expected['compact_pinmap_bytes']
  ck('exact five-file sum '+str(n)+str(signed),lengths['five_capture_metadata_bytes_for_observed_widths']==five)
  ck('necessary margin arithmetic only '+str(n)+str(signed),lengths['provider_margin_after_only_five_capture_metadata_files_for_observed_widths']==1947615720-sum(sizes.values())-five)
  for record in (widths,lengths):
   ck('all advisory authority false '+str(n)+str(signed),all(record[k]is False for k in FALSE))
   ck('no observed/model rows or payload map emitted '+str(n)+str(signed),not(set(record)&{'input_refs','inventory','rows','first_reads','second_reads','leaf_identities','parent_identities','identity','ancestors'}))
  fixture_count+=1
for label,mutate in [('symlink ancestor',lambda s:setattr(s[parents[0]],'st_mode',stat.S_IFLNK)),('nonregular leaf',lambda s:setattr(s[paths[0]],'st_mode',stat.S_IFIFO)),('hardlinked leaf',lambda s:setattr(s[paths[0]],'st_nlink',2)),('size drift',lambda s:setattr(s[paths[0]],'st_size',-1)),('boolean leaf identity',lambda s:setattr(s[paths[0]],'st_uid',True)),('boolean ancestor identity',lambda s:setattr(s[parents[0]],'st_ino',True))]:
 bad=copy.deepcopy(snapshots);mutate(bad)
 refusal(label,lambda:ns['collect_widths'](pins,sizes,lambda p:bad[p]))
for label,mutate in [('path-order drift',lambda w:w.update(sorted_leaf_paths_sha256='0'*64)),('parent-order drift',lambda w:w.update(sorted_unique_ancestor_paths_sha256='0'*64)),('missing leaf',lambda w:w['leaf_identity_decimal_widths'].pop()),('wrong fields',lambda w:w['parent_identity_fields'].reverse()),('zero width',lambda w:w['leaf_identity_decimal_widths'][0].__setitem__(0,0)),('boolean width',lambda w:w['leaf_identity_decimal_widths'][0].__setitem__(0,True)),('wrong size width',lambda w:w['leaf_identity_decimal_widths'][0].__setitem__(6,99))]:
 bad=copy.deepcopy(widths);mutate(bad)
 refusal(label,lambda:ns['serializer_lengths_from_widths'](pins,sizes,bad))
for p in ('relative','/a//b','/a/../b','/a/./b','/a\\b','/a\x00b'):
 refusal('noncanonical selected path '+repr(p),lambda p=p:ns['selected_paths']({p:'a'*64},{p:1}))
refusal('bool size',lambda:ns['selected_paths']({'/a':'a'*64},{'/a':True}))
refusal('leaf cap',lambda:ns['selected_paths']({'/a':'a'*64},{'/a':268435457}))
refusal('total cap',lambda:ns['selected_paths']({('/a'+str(i)):'a'*64 for i in range(9)},{('/a'+str(i)):268435456 for i in range(9)}))
refusal('leaf ancestor overlap',lambda:ns['selected_paths']({'/a':'a'*64,'/a/b':'b'*64},{'/a':0,'/a/b':1}))
for count,accepted in ((16383,True),(16384,False)):
 p={('/a'+str(i)):'a'*64 for i in range(count)};z={name:0 for name in p}
 if accepted:ck('16383 leaves reserve one history slot',len(ns['selected_paths'](p,z)[0])==count)
 else:refusal('16384 leaves rejected',lambda:ns['selected_paths'](p,z))
# Exercise source metadata read with an entirely fictional os interface.
saved_os=ns['os'];raw_metadata=b'{"fictional":true}\n'
class Stream:
 def __enter__(self):return self
 def __exit__(self,*args):return False
 def read(self,n):events.append(('read',n));return raw_metadata
events=[]
base_stat=types.SimpleNamespace(st_mode=stat.S_IFREG|0o600,st_uid=1,st_gid=1,st_dev=1,st_ino=1,st_nlink=1,st_size=len(raw_metadata),st_mtime_ns=1,st_ctime_ns=1)
def mock_open(p,flags):events.append(('open',str(p),flags));return 23
def mock_fdopen(fd,mode,closefd):events.append(('fdopen',fd,mode,closefd));return Stream()
mock=types.SimpleNamespace(O_RDONLY=0,O_NONBLOCK=2048,O_NOFOLLOW=131072,open=mock_open,fstat=lambda fd:base_stat,fdopen=mock_fdopen,close=lambda fd:events.append(('close',fd)))
ns['os']=mock
ref={'path':str(E/'FICTIONAL_METADATA_NOT_CREATED.json'),'sha256':hashlib.sha256(raw_metadata).hexdigest()}
ck('fictional metadata read exact bytes',ns['source_read'](ref)==raw_metadata)
ck('read-only nofollow nonblock bootstrap flags',events[0][2]==2048|131072)
ck('bounded metadata read and close',('read',len(raw_metadata)+1)in events and events[-1]==('close',23))
events.clear();badref={**ref,'sha256':'0'*64};refusal('metadata hash mutation',lambda:ns['source_read'](badref));ck('fd closes on hash failure',events[-1]==('close',23))
ns['os']=saved_os
# Static main and filesystem boundary: payload collector receives only lstat;
# source metadata opener is called for SELF and exactly three fixed descriptors.
defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
main=defs['main'];calls=[n for n in ast.walk(main)if isinstance(n,ast.Call)]
source_calls=[n for n in calls if isinstance(n.func,ast.Name)and n.func.id=='source_read']
ck('exact four bootstrap source metadata reads',len(source_calls)==4)
ck('bootstrap descriptors fixed by main',sorted(ast.unparse(n.args[0])for n in source_calls)==['CENSUS','DECLARATION','ROOT_OBSERVATION','source'])
collector_calls=[n for n in calls if isinstance(n.func,ast.Name)and n.func.id=='collect_widths']
ck('exact os.lstat only collector injection',len(collector_calls)==1 and ast.unparse(collector_calls[0].args[2])=='os.lstat')
for name in ('selected_paths','collect_widths','serializer_lengths_from_widths'):
 n=defs[name]
 bad_calls=[ast.unparse(x.func)for x in ast.walk(n)if isinstance(x,ast.Call)and isinstance(x.func,ast.Attribute)and x.func.attr in ('open','read_bytes','read_text','stat','lstat','write_text','write_bytes')]
 ck('no payload I/O in pure phase '+name,bad_calls==[])
ck('outputs created only after successful collection and arithmetic',ast.get_source_segment(raw.decode(),main).index('OUTPUT.mkdir')>ast.get_source_segment(raw.decode(),main).index('lengths=serializer_lengths_from_widths'))
ck('source guard excludes main under review',isinstance(tree.body[-1],ast.If)and ast.unparse(tree.body[-1].test)=="__name__ == '__main__'")
read(Path(__file__))
record={'schema':'promotion_v13_advisory_identity_width_independent_source_review_v1','reviewer':'/root/control_adapters','source_author':'/root/phase_admission','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'source':{'path':str(A/'observe.py'),'sha256':checked[str(A/'observe.py')]},'checked_files':dict(sorted(checked.items())),'author_manifest':{'path':str(A/'manifest.json'),'sha256':checked[str(A/'manifest.json')]},'author_freeze':{'path':str(A/'freeze.json'),'sha256':checked[str(A/'freeze.json')]},'own_actual_integer_serializer_fixtures':fixture_count,'pure_function_scope':'Only synthetic snapshots and fictional metadata fd callbacks. Exact native integer decimal widths, including signs, model encoded length only. All record shapes are in-memory; no positive modeled rows emitted.','limitations':['One advisory lstat pass does not establish race-free identities or current payload hashes.','Exact serializer lengths apply to the observed path/size/width successful shapes, not future capture or expanded U/K/R outputs.','Payload paths are opened only by future actual capture, not this source. The four main bootstrap reads are exact source/metadata records.','Memory/heap/RSS, failures and all later controls remain separate phase obligations.'],'production_main_called':False,'real_payload_stat_called':False,'payload_contents_read':False,'runtime_binding_or_history_issued':False,'phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'review.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'source_review_passed':True,'checks':len(checks),'checked_files':len(checked),'review_sha256':hashlib.sha256((H/'review.json').read_bytes()).hexdigest(),'production_main_called':False,'full_port_complete':False},sort_keys=True))
