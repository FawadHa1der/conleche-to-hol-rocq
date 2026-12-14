"""Independent pure retarget review. Fictional clearances stay in memory."""
import ast,copy,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=str(R/'verification/cloud');E=R/'verification/cloud/evidence'
O=E/'persistent-string-promotion-v13-d12-binding-capture-retarget-source-v1';D=O/'independent-v1'
SOURCE=O/'build.draft02.py';PIN='69140f1e210f403bbba9550c9eefc31084fd03e53e3633a6ac7d9e44bb9396ea'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p,b):return {'path':p,'sha256':sha(b)}
checks=[];rejected=[];events=[];guard=False
def ck(x,label):
 if not x:raise AssertionError(label)
 checks.append(label)
def bounded(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 with p.open('rb')as f:b=f.read(16*2**20+1)
 assert len(b)==s.st_size;b.decode('utf-8');return b
raw=bounded(SOURCE);ck(sha(raw)==PIN and len(raw)==17941,'selected source exact pin')
oldraw=bounded(O/'build.draft01.py');ck(sha(oldraw)=='dcc423b34e0ed73baf049f20813ef9667d1b11344363a75365043eaa3912a747','draft01 preserved')
addition=b" need(root['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v8'and peer['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v8','exact retained MAT source-clearance semantic schemas')\n need(same(root['source'],MAT)and same(peer['source'],MAT),'MAT reviews bind the exact current materializer source descriptor')\n need(root['compiler_launch_authorized']is peer['compiler_launch_authorized']is False and root['gate_issued']is root['actual_full_preparation_accepted']is False,'MAT source clearances grant no compiler/gate/preparation authority')\n"
ck(raw.count(addition)==1 and raw.replace(addition,b'',1)==oldraw,'only three MAT predicate lines added')
for n in ast.walk(ast.parse(raw)):
 if isinstance(n,ast.Call):
  name=n.func.id if isinstance(n.func,ast.Name)else n.func.attr if isinstance(n.func,ast.Attribute)else ''
  ck(name not in {'open','exec','eval','compile','now','utcnow','time','sleep','system','Popen','read_bytes','write_bytes','stat','lstat','listdir','scandir'},'generator contains no operational call '+name)
g={'__name__':'_independent_pure_source_retarget','__file__':str(SOURCE)}
exec(compile(raw,str(SOURCE),'exec'),g)
def audit(event,args):
 if guard and(event in {'open','exec','import','os.listdir','os.scandir','os.system','subprocess.Popen','socket.__new__'}or event.startswith('os.spawn')):
  events.append(event);raise AssertionError('operational event in pure API: '+event)
sys.addaudithook(audit)
def call(fn,*args):
 global guard
 guard=True
 try:return fn(*args)
 finally:guard=False
def no(fn,*args,label):
 try:call(fn,*args)
 except (ValueError,KeyError,TypeError):rejected.append(label);return
 raise AssertionError('invalid fixture accepted '+label)
fixed={}
for d in [*g['FIXED'].values(),g['MAT'],{'path':g['MAT_ROOT'],'sha256':'ad3dc387a9e1be4544c11e86cf0f50ef6f940cdf323eb10ce132c010c8e67400'},{'path':g['MAT_PEER'],'sha256':'87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149'}]:
 b=bounded(Path(d['path']));ck(sha(b)==d['sha256'],'actual finite source metadata '+d['path']);fixed[d['path']]=b
ck(len(fixed)==10,'ten actual fixed source metadata buffers')
def put(buffers,p,doc):
 b=enc(doc);buffers[p]=b;return ref(p,b)
def pair(buffers,role,source):
 root=C+'/fictional-independent-D12-'+role+'-root.json';peer=C+'/evidence/fictional-independent-D12-'+role+'-peer.json'
 base={'schema':'unissued_independent_in_memory_fixture_v1','recorded_utc':'2001-01-01T00:00:00+00:00','source_review_passed':True,'blocking_findings':[],**g['FALSE']}
 pr=put(buffers,peer,{**base,'reviewer':'fictional; not issued','checked_files':{source['path']:source['sha256']}})
 rr=put(buffers,root,{**base,'issuer':'root','independent_source_review':pr,'checked_files':{source['path']:source['sha256'],pr['path']:pr['sha256']}})
 return rr,pr
m=copy.deepcopy(fixed);driver=b'# Fictional independent driver bytes. Never executed or placed.\n';m[g['DRIVER']]=driver;dr=ref(g['DRIVER'],driver)
rr,pr=pair(m,'driver',dr);bp={'schema':'promotion_v13_D12_binder_source_retarget_parameters_v1','driver':dr,'driver_root':rr,'driver_peer':pr,**g['FALSE']}
before=copy.deepcopy((bp,m));bf,br=call(g['build_binder'],bp,m);ck((bp,m)==before,'binder does not mutate supplied parameters/buffers')
m[g['BINDER']]=bf[g['BINDER']];bindref=ref(g['BINDER'],m[g['BINDER']]);rr,pr=pair(m,'binder',bindref)
choice=json.loads(m[g['FIXED']['choice']['path']]);companion=json.loads(m[g['FIXED']['companion']['path']])
proposal=json.loads(m[g['FIXED']['old_proposal']['path']]);proposal['paths']=copy.deepcopy(choice['paths'])
proposal_ref=put(m,choice['chosen_proposal_path'],proposal)
cp={'schema':'promotion_v13_D12_capture_builder_retarget_parameters_v1','binder_parameters':bp,'binder':bindref,'binder_root':rr,'binder_peer':pr,'path_proposal':proposal_ref,'materializer_root':ref(g['MAT_ROOT'],m[g['MAT_ROOT']]),'materializer_peer':ref(g['MAT_PEER'],m[g['MAT_PEER']]),**g['FALSE']}
before=copy.deepcopy((cp,m));cf,cr=call(g['build_capture_builder'],cp,m);ck((cp,m)==before,'capture retarget does not mutate supplied parameters/buffers')
ck(set(bf)=={g['BINDER']}and set(cf)=={g['KNOWN'],g['CAPTURE_BUILDER']},'exact one/two held buffers only')
def assignment(b,name):
 return next(n for n in ast.parse(b).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def val(b,name):return ast.literal_eval(assignment(b,name).value)
def segment(b,node):
 ls=b.splitlines(keepends=True);a=sum(map(len,ls[:node.lineno-1]))+node.col_offset;z=sum(map(len,ls[:node.end_lineno-1]))+node.end_col_offset
 return a,z
def neutral(b,names):
 edits=[]
 for name in names:
  a,z=segment(b,assignment(b,name).value);edits.append((a,z,b'<'+name.encode()+b'>'))
 for a,z,v in sorted(edits,reverse=True):b=b[:a]+v+b[z:]
 return b
def definitions(b):return {n.name:b[slice(*segment(b,n))]for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
ob=fixed[g['FIXED']['binder']['path']];oc=fixed[g['FIXED']['capture']['path']];nb=bf[g['BINDER']];nc=cf[g['CAPTURE_BUILDER']]
ck(neutral(ob,['D','DRIVER'])==neutral(nb,['D','DRIVER']),'all binder bytes outside two RHS spans unchanged')
ck(definitions(ob)==definitions(nb)and len(definitions(nb))==15,'all fifteen binder definition bytes unchanged')
ck(val(nb,'D')==g['D12']and val(nb,'DRIVER')==bp['driver'],'exact binder two literal values')
ck(val(nb,'SESSIONS')==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'history13 genuine NULL unchanged')
names=['D','CAPTURE','ROOT_LAUNCH','ACCEPTANCE_CONTRACT','FIXED']
ck(neutral(oc,names)==neutral(nc,names),'all capture bytes outside five RHS spans unchanged')
ck(definitions(oc)==definitions(nc)and len(definitions(nc))==14,'all fourteen capture definition bytes unchanged')
ck(val(nc,'D')==g['D12']and val(nc,'CAPTURE')==str(Path(choice['paths']['capture']['SELF']).parent)and val(nc,'ROOT_LAUNCH')==companion['ROOT_LAUNCH']and val(nc,'ACCEPTANCE_CONTRACT')==companion['ACCEPTANCE_CONTRACT'],'four exact capture destination literals')
fixed_expected=val(oc,'FIXED');fixed_expected.update(binder=bindref,binder_peer=cp['binder_peer'],known_parameters=ref(g['KNOWN'],cf[g['KNOWN']]),path_proposal=cp['path_proposal'])
ck(val(nc,'FIXED')==fixed_expected,'only exact four FIXED entries changed')
known_expected=json.loads(fixed[g['FIXED']['known']['path']]);known_expected['dependencies'].update(materializer=g['MAT'],materializer_root_review=cp['materializer_root'],materializer_peer_review=cp['materializer_peer'])
ck(cf[g['KNOWN']]==enc(known_expected),'exact JSON serialization with only three MAT dependency changes')
ck(json.loads(cf[g['KNOWN']])['dependencies']['physical_selection']is None,'physical selection remains unissued')
for rep in [br,cr]:
 ck(all(rep[k]is False for k in ['declared_map_leaves_recursively_read','binding_or_history_generation_called','capture_packet_build_called','operational_source_imported_or_executed','canonical_sources_or_controls_written','root_assertion_or_timestamp_or_session_issued','runtime_admission',*g['FALSE']]),'pure output report false authority and operation flags')
for func,p in [(g['build_binder'],g['pending_parameters']()['binder']),(g['build_capture_builder'],g['pending_parameters']()['capture_builder'])]:no(func,p,m,label='pending NULL descriptors')
# Ledger witnesses are entirely fictional; no matching path is read from disk.
lp=C+'/fictional-independent-ledger.json';lb=b'fictional metadata';good=ref(lp,lb);bad={'path':lp,'sha256':'0'*64}
for read_first in [False,True]:
 md=g['Metadata']({lp:lb})
 if read_first:
  call(md.raw,good);no(md.claim,lp,bad['sha256'],label='read then conflicting declaration')
 else:
  call(md.claim,lp,bad['sha256']);no(md.raw,good,label='declaration then conflicting read')
md=g['Metadata']({lp:lb});call(md.claim,lp,good['sha256']);call(md.claim,lp,good['sha256']);ck(md.checked=={},'same repeated declaration makes no read')
call(md.raw,good);call(md.claim,lp,good['sha256']);ck(md.checked=={lp:good['sha256']}and md.declared==md.checked,'consistent claim/read relation retained')
no(md.claim,lp,'0'*64,label='cross declared hash conflict')
def mutate(p,buffers,role,side,change):
 q=p['binder_parameters']if role=='driver'else p;prefix={'driver':'driver','binder':'binder','MAT':'materializer'}[role];rk=prefix+'_root';pk=prefix+'_peer';key=rk if side=='root'else pk
 d=json.loads(buffers[q[key]['path']]);change(d);q[key]=put(buffers,q[key]['path'],d)
 if side=='peer':
  root=json.loads(buffers[q[rk]['path']]);root['independent_source_review']=q[pk]
  if q[pk]['path']in root['checked_files']:root['checked_files'][q[pk]['path']]=q[pk]['sha256']
  q[rk]=put(buffers,q[rk]['path'],root)
for side in ['root','peer']:
 for key,value in [('schema','wrong semantic schema'),('source',{'path':g['MAT']['path'],'sha256':'0'*64}),('compiler_launch_authorized',True)]:
  q,n=copy.deepcopy((cp,m));mutate(q,n,'MAT',side,lambda d,k=key,v=value:d.__setitem__(k,v));no(g['build_capture_builder'],q,n,label='MAT '+side+' '+key)
for key in ['gate_issued','actual_full_preparation_accepted']:
 q,n=copy.deepcopy((cp,m));mutate(q,n,'MAT','root',lambda d,k=key:d.__setitem__(k,True));no(g['build_capture_builder'],q,n,label='MAT root '+key)
for side in ['root','peer']:
 q,n=copy.deepcopy((cp,m));mutate(q,n,'MAT',side,lambda d:d['checked_files'].__setitem__(C+'/fictional-extra-source.json','0'*64));no(g['build_capture_builder'],q,n,label='exact MAT map rejects additional leaf '+side)
for target in [g['BINDER'],g['KNOWN'],g['CAPTURE_BUILDER'],g['D12']+'/history-selection.json',choice['paths']['capture']['REQUEST'],companion['ROOT_LAUNCH']+'/tool-terminal-collection.json']:
 q,n=copy.deepcopy((cp,m));mutate(q,n,'driver','root',lambda d,t=target:d['checked_files'].__setitem__(t,'0'*64));no(g['build_capture_builder'],q,n,label='future output declared '+target)
for target in [g['FIXED']['choice']['path'],g['MAT_ROOT']]:
 q,n=copy.deepcopy((cp,m));mutate(q,n,'driver','root',lambda d,t=target:d['checked_files'].__setitem__(t,'0'*64));no(g['build_capture_builder'],q,n,label='cross-stage stale declaration '+target)
for role in ['driver','binder']:
 q,n=copy.deepcopy((cp,m));param=q['binder_parameters']if role=='driver'else q
 mutate(q,n,role,'peer',lambda d,r=param[role+'_root']:d['checked_files'].__setitem__(r['path'],r['sha256']))
 no(g['build_capture_builder'],q,n,label='peer cannot select '+role+' root')
q,n=copy.deepcopy((cp,m));unread=C+'/fictional-unread-source.json';mutate(q,n,'driver','root',lambda d:d['checked_files'].__setitem__(unread,'0'*64));out,rep=call(g['build_capture_builder'],q,n)
ck(out==cf and unread not in rep['checked_source_metadata'],'review-map declarations do not recursively select/read leaves')
ck(not events,'guard observed no I/O import exec or process event inside pure APIs')
report={'schema':'promotion_v13_D12_pure_retarget_independent_source_review_v1','selected_source':{'path':str(SOURCE),'sha256':PIN,'bytes':len(raw)},'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'semantic_rejection_count':len(rejected),'check_labels':checks,'rejection_labels':rejected,'observed_source_metadata_pins':{p:{'sha256':sha(b),'bytes':len(b)}for p,b in fixed.items()},'fictional_clearance_fixture_scope':'All driver, binder and proposal fixture records remain in memory; no fixture authority or emitted source is placed.','fictional_output_checks':{'binder_definition_count':15,'capture_definition_count':14,'history_jobs':13,'MAT_peer_map_count':28,'MAT_root_map_count':29,'full11_closed24_function_bytes_preserved':True},'draft01_preserved_uninvoked_by_this_review':True,'actual_driver_binder_or_proposal_clearance_claimed':False,'guard_events':events,'emitted_source_modules_executed':False,'actual_binding_history_capture_request_generated':False,'actual_targets_written':False,'root_authority_issued':False,'clock_or_session_observation_issued':False,'source_or_metadata_only':True,'runtime_admission':False,**g['FALSE']}
b=enc(report)
with (D/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(D/'review.json'),'sha256':sha(b),'bytes':len(b)},'check_count':len(checks),'semantic_rejection_count':len(rejected),'guard_events':events,'full_port_complete':False},sort_keys=True))
