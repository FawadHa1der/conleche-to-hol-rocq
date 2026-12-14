"""Pure source tests with fictional, in-memory authority records. No target writes."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();source=O/'build.draft03.py';raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
n={'__name__':'_fictional_source_tests'};exec(compile(raw,str(source),'exec'),n)
checks=[];negative=[]
def check(label,v):
 if not v:raise AssertionError(label)
 checks.append(label)
def rejects(label,f,contains=None):
 try:f()
 except Exception as e:
  if contains is not None and contains not in str(e):raise AssertionError((label,str(e),contains))from e
  checks.append(label);negative.append({'case':label,'exception':type(e).__name__,'message':str(e)});return
 raise AssertionError('accepted '+label)
metadata={v['path']:Path(v['path']).read_bytes()for v in n['FIXED'].values()}
oldconfig=json.loads(metadata[n['FIXED']['configuration']['path']])
for refs in (oldconfig['known_source_anchors'],oldconfig['pending_pre_selection_descriptors']):
 for v in refs.values():metadata[v['path']]=Path(v['path']).read_bytes()
enc=n['encode'];ref=n['ref'];T=n['TARGETS'];F=n['FALSE']
files,sreport=n['build_static'](metadata);metadata.update(files)
expected=json.loads((O/'static-test-results.json').read_bytes())['held_output_descriptors']
check('identical sealed static three buffers',expected=={p:{'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}for p,b in files.items()})
check('first stage exact frozen implementation',ast.get_source_segment(raw.decode(),next(v for v in ast.parse(raw).body if isinstance(v,ast.FunctionDef)and v.name=='_static'))==ast.get_source_segment((O/'static.draft01.py').read_text(),next(v for v in ast.parse((O/'static.draft01.py').read_bytes()).body if isinstance(v,ast.FunctionDef)and v.name=='_static')))
def authority(stage,required,base=None,root_path=None,peer_path=None,root_extra=None,peer_extra=None):
 m=dict(metadata if base is None else base);prefix=str(O)+'/fictional-in-memory-only/'
 pp=peer_path or prefix+stage+'-peer.json';rp=root_path or prefix+stage+'-root.json'
 peer={'source_review_passed':True,'blocking_findings':[],'checked_files':dict(required),**F}
 if peer_extra:peer.update(copy.deepcopy(peer_extra))
 pb=enc(peer);pr=ref(pp,pb);m[pp]=pb
 root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':dict(required),'independent_source_review':pr,**F}
 if root_extra:root.update(copy.deepcopy(root_extra))
 rb=enc(root);rr=ref(rp,rb);m[rp]=rb
 return rr,pr,m
staticpins={p:hashlib.sha256(b).hexdigest()for p,b in files.items()}
rr,pr,metadata=authority('planner',staticpins)
dp={'schema':'promotion_v13_retry_driver_parameters_v1','planner_root':rr,'planner_peer':pr,**F}
df,dr=n['build_driver'](dp,metadata);metadata.update(df)
rr,pr,metadata=authority('driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()})
bp={'schema':'promotion_v13_retry_binder_parameters_v1','driver_parameters':dp,'driver_root':rr,'driver_peer':pr,**F}
bf,br=n['build_binder'](bp,metadata);metadata.update(bf)
rr,pr,metadata=authority('binder',{p:hashlib.sha256(b).hexdigest()for p,b in bf.items()})
cp={'schema':'promotion_v13_retry_capture_builder_parameters_v1','binder_parameters':bp,'binder_root':rr,'binder_peer':pr,**F}
cf,cr=n['build_capture_builder'](cp,metadata)
for name,fun,params,held,report in [('driver',n['build_driver'],dp,df,dr),('binder',n['build_binder'],bp,bf,br),('capture',n['build_capture_builder'],cp,cf,cr)]:
 again,againreport=fun(params,metadata);check(name+' deterministic held source and report',again==held and againreport==report)
 check(name+' exact source output only',set(held)=={T[name]})
 check(name+' grants no authority',all(report[k]is False for k in F)and report['root_records_issued']is False)
 baseline=metadata[n['FIXED'][name]['path']].decode();new=held[T[name]].decode();slots=set(report['delta']['changed_assignments']);a=ast.parse(baseline);b=ast.parse(new)
 for tree in(a,b):
  for v in tree.body:
   if isinstance(v,ast.Assign)and len(v.targets)==1 and isinstance(v.targets[0],ast.Name)and v.targets[0].id in slots:v.value=ast.Constant(value='REVIEWED_CONSTANT_SLOT')
 check(name+' all other AST conserved',ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False))
 for v in ast.parse(baseline).body:
  if isinstance(v,(ast.FunctionDef,ast.ClassDef)):
   other=next(w for w in ast.parse(new).body if type(w)is type(v)and w.name==v.name)
   check(name+' entire function/class bytes conserved '+v.name,ast.get_source_segment(baseline,v)==ast.get_source_segment(new,other))
 check(name+' all generated source compiles without running',isinstance(compile(new,T[name],'exec'),type(compile('','fixture','exec'))))
 for key in F:
  bad=copy.deepcopy(params);bad[key]=True;rejects(name+' authority '+key,lambda bad=bad,fun=fun:fun(bad,metadata),'stage schema/no authority')
 bad=copy.deepcopy(params);bad['unreviewed']=False;rejects(name+' extra parameter',lambda bad=bad,fun=fun:fun(bad,metadata),'closed stage parameters')
 for key in params:
  bad=copy.deepcopy(params);del bad[key];rejects(name+' missing parameter '+key,lambda bad=bad,fun=fun:fun(bad,metadata),'closed stage parameters')
check('driver D uses Path division directly',"D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'"in df[T['driver']].decode())
check('binder history sessions unchanged',n['assigned'](bf[T['binder']],'SESSIONS')==n['assigned'](metadata[n['FIXED']['binder']['path']],'SESSIONS'))
check('binder source fixed history and parts unchanged',n['assigned'](bf[T['binder']],'FIXED')==n['assigned'](metadata[n['FIXED']['binder']['path']],'FIXED'))
oldcapture=n['assigned'](metadata[n['FIXED']['capture']['path']],'FIXED');newcapture=n['assigned'](cf[T['capture']],'FIXED')
check('capture generic materializer/collector/downstream pins unchanged',all(newcapture[k]==v for k,v in oldcapture.items()if k not in ('binder','binder_peer','path_proposal')))
for name,params,fun,stage,required,keyroot,keypeer in [('planner',dp,n['build_driver'],'planner',staticpins,'planner_root','planner_peer'),('driver',bp,n['build_binder'],'driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()},'driver_root','driver_peer'),('binder',cp,n['build_capture_builder'],'binder',{p:hashlib.sha256(b).hexdigest()for p,b in bf.items()},'binder_root','binder_peer')]:
 for output in T.values():
  for which in ('root','peer'):
   r,p,m=authority(stage,required,root_path=output if which=='root'else None,peer_path=output if which=='peer'else None)
   bad=copy.deepcopy(params);bad[keyroot]=r;bad[keypeer]=p
   rejects(name+' rehashed '+which+' aliases generated '+output,lambda bad=bad,m=m,fun=fun:fun(bad,m))
 for path in [n['E']+'/persistent-string-promotion-boundary-preparation-v11/forged.json',n['E']+'/persistent-string-promotion-boundary-preparation-root-launch-v11/forged.json',n['D']+'/source-resolution-observation-future/review.json']:
  r,p,m=authority(stage,required,root_path=path);bad=copy.deepcopy(params);bad[keyroot]=r;bad[keypeer]=p
  rejects(name+' rehashed future review '+path,lambda bad=bad,m=m,fun=fun:fun(bad,m),'external review/role must not alias')
 for field,v in [('source_review_passed',False),('blocking_findings',['fixture blocker']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True)]:
  for side in ('root','peer'):
   r,p,m=authority(stage,required,root_extra={field:v}if side=='root'else None,peer_extra={field:v}if side=='peer'else None);bad=copy.deepcopy(params);bad[keyroot]=r;bad[keypeer]=p
   rejects(name+' rehashed '+side+' '+field,lambda bad=bad,m=m,fun=fun:fun(bad,m),'positive source-only clearance')
 for side in ('root','peer'):
  reduced=dict(required);reduced.pop(next(iter(reduced)))
  r,p,m=authority(stage,required,root_extra={'checked_files':reduced}if side=='root'else None,peer_extra={'checked_files':reduced}if side=='peer'else None);bad=copy.deepcopy(params);bad[keyroot]=r;bad[keypeer]=p
  rejects(name+' rehashed missing required '+side+' pin',lambda bad=bad,m=m,fun=fun:fun(bad,m),'complete required concrete source pins')
 for path in ['/tmp/foreign-source.json',n['C']+'/../escape.json',n['C']+'/.env',n['E']+'/persistent-string-promotion-boundary-preparation-v11/future.json',T['capture']]:
  changed=dict(required);changed[path]='0'*64;r,p,m=authority(stage,required,peer_extra={'checked_files':changed});bad=copy.deepcopy(params);bad[keyroot]=r;bad[keypeer]=p
  rejects(name+' rehashed invalid checked map '+path,lambda bad=bad,m=m,fun=fun:fun(bad,m))
# Fictional root role metadata remains only in memory; no current authority is issued.
template=json.loads(files[T['template']]);proposal=json.loads(files[T['proposal']]);role=json.loads(metadata[n['FIXED']['role']['path']]);role['paths']=proposal['paths'];role['source_references']['path_proposal']=ref(T['proposal'],files[T['proposal']]);role['source_references']['pending_selection_contract']=ref(T['template'],files[T['template']]);role['recorded_utc']='2000-01-01T00:00:00+00:00';role['root_planner_authorship_clarification']='Fictional in-memory helper test; no actual authority.'
rolepath=str(O)+'/fictional-in-memory-only/role.json';roleb=enc(role);roleref=ref(rolepath,roleb);metadata[rolepath]=roleb
vp={'schema':'promotion_v13_retry_resolved_selection_parameters_v1','driver_parameters':dp,'role_contract':roleref,**F}
config=copy.deepcopy(template);pending=n['assigned'](metadata[n['FIXED']['driver']['path']],'FIXED');pending.update(selection_assembler_source=ref(T['planner'],files[T['planner']]),selection_assembler_source_peer=dp['planner_peer'],selection_assembler_source_root=dp['planner_root'],role_specific_pre_selection_static_contract=roleref);config['pending_pre_selection_descriptors']=pending
known=config['known_source_anchors'];pins={};origins={}
def add(mapping,label):
 for p,h in mapping.items():
  assert p not in pins or pins[p]==h
  pins[p]=h;origins.setdefault(p,[]).append(label)
projection=json.loads(metadata[known['base_projection']['path']]);add(projection['physical_input_refs'],'fixed_physical_projection');add({v['path']:v['sha256']for v in known.values()},'fixed_static_anchor');add({v['path']:v['sha256']for v in pending.values()},'resolved_static_anchor')
for row in config['explicit_source_map_closures']:add(json.loads(metadata[row['descriptor']['path']])['checked_files'],row['role']+'.checked_files')
for name in n['REVIEW_SLOTS']:add(json.loads(metadata[pending[name]['path']])['checked_files'],name+'.checked_files')
add({T['template']:ref(T['template'],files[T['template']])['sha256']},'fixed_selection_contract')
old=json.loads(metadata[n['FIXED']['declaration']['path']]);decl=copy.deepcopy(old);decl.update(input_refs=dict(sorted(pins.items())),origins={p:origins[p]for p in sorted(origins)},file_count=len(pins),authenticated_source_metadata=dict(sorted(({T['template']:ref(T['template'],files[T['template']])['sha256']}|{v['path']:v['sha256']for v in known.values()}|{v['path']:v['sha256']for v in pending.values()}).items())))
validation=n['validate_resolved_declaration'](vp,metadata,config,decl)
check('full15714 immutable pins preserved in fictional closure',all(pins.get(p)==h for p,h in old['input_refs'].items()))
check('mandatory exact937 freeze present',pins[n['FIXED']['freeze']['path']]==n['FIXED']['freeze']['sha256'])
check('every resolved new anchor present',all(pins[v['path']]==v['sha256']for v in pending.values()))
check('all12 named old/current maps closed',all(all(pins[p]==h for p,h in json.loads(metadata[row['descriptor']['path']])['checked_files'].items())for row in config['explicit_source_map_closures']))
check('initialH reserve distinct from laterKR reserve',validation['initial_SC_plus_H_count_fits']is True and validation['later_U_plus_K_R_requires_U_at_most']==16382 and validation['complete_final_U_K_R_admitted']is False)
check('fictional validation no actual authority',all(validation[k]is False for k in F))
for p in [next(iter(old['input_refs'])),n['FIXED']['freeze']['path'],pending['selection_assembler_source_peer']['path']]:
 bad=copy.deepcopy(decl);del bad['input_refs'][p];bad['file_count']-=1
 rejects('declaration removed mandatory pin '+p,lambda bad=bad:n['validate_resolved_declaration'](vp,metadata,config,bad),'exact complete derived declaration')
for field,v in [('file_count',16384),('origins',{}),('authenticated_source_metadata',{}),('physical_bytes',1),('generated_history',{}),('execution_authorization',True),('full_port_complete',True),('all_later_controls_counted',True),('base_file_count',15310)]:
 bad=copy.deepcopy(decl);bad[field]=v;rejects('declaration wrong '+field,lambda bad=bad:n['validate_resolved_declaration'](vp,metadata,config,bad))
for field,v in [('history',{'jobs':14}),('limits',{'files':20000}),('phase_equations',{})]:
 bad=copy.deepcopy(config);bad[field]=v;rejects('configuration changes '+field,lambda bad=bad:n['validate_resolved_declaration'](vp,metadata,bad,decl),'all fixed resolved fields unchanged')
for field,v in [('issuer','peer'),('source_only',False),('runtime_admission',True),('initial_selection_scope',[]),('excluded_until_later',[' ']),('allocation_obligations',[False]),('later_required_controls',{}),('root_planner_authorship_clarification',''),('recorded_utc','2000-01-01T00:00:00')]:
 changed=copy.deepcopy(role);changed[field]=v;b=enc(changed);r=ref(rolepath,b);m=dict(metadata);m[rolepath]=b;params=copy.deepcopy(vp);params['role_contract']=r;conf=copy.deepcopy(config);conf['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract']=r
 rejects('rehashed role invalid '+field,lambda params=params,m=m,conf=conf:n['validate_resolved_declaration'](params,m,conf,decl))
for p,h in [('/tmp/x','0'*64),('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','0'*64),('/workspace/conleche-to-hol-rocq/../x','0'*64),(n['C']+'/.env','0'*64)]:rejects('selected foreign/noncanonical '+p,lambda p=p,h=h:n['selected_pin'](p,h))
for text in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:rejects('strict JSON '+text.decode(),lambda text=text:n['strict'](text))
for v in [None,[],{'a':bytearray(b'x')},{'a':b'x'*(32*2**20+1)}]:rejects('metadata limit/type '+str(type(v)),lambda v=v:n['Metadata'](v))
forbidden={'open','read_bytes','read_text','write_bytes','write_text','lstat','stat','mkdir','iterdir','now','utcnow','exec','eval','prepare','materialize','create_owner','make_provider','main'}
names={v.func.attr if isinstance(v.func,ast.Attribute)else v.func.id if isinstance(v.func,ast.Name)else ''for v in ast.walk(ast.parse(raw))if isinstance(v,ast.Call)}
check('selected source has no filesystem clock execution provider or consumer call',not(names&forbidden))
# Declared audit-map consistency: no new read, selection or runtime authority.
oldraw=(O/'build.draft02.py').read_bytes();assert hashlib.sha256(oldraw).hexdigest()=='d7443e0ce3189d297b2e8f496cbd61333860052f5c9d1672c2f8ba80a5c96a16'
oldn={'__name__':'_preserved_gap_fixture'};exec(compile(oldraw,str(O/'build.draft02.py'),'exec'),oldn)
for later in ('binder_root','binder_peer'):
 for side in ('root','peer'):
  claim={p:hashlib.sha256(b).hexdigest()for p,b in df.items()};claim[cp[later]['path']]='0'*64
  r,p,m=authority('driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()},root_extra={'checked_files':claim}if side=='root'else None,peer_extra={'checked_files':claim}if side=='peer'else None)
  changed=copy.deepcopy(cp);changed['binder_parameters']['driver_root']=r;changed['binder_parameters']['driver_peer']=p
  oldfiles,_=oldn['build_capture_builder'](changed,m)
  check('preserved02 demonstrates declared-map gap '+side+' -> '+later,oldfiles==cf)
  rejects('rehashed cross-stage declared conflict '+side+' -> '+later,lambda changed=changed,m=m:n['build_capture_builder'](changed,m),'read conflicts with declared clearance pin')
claim={p:hashlib.sha256(b).hexdigest()for p,b in df.items()};claim[cp['binder_root']['path']]=cp['binder_root']['sha256'];claim[cp['binder_peer']['path']]=cp['binder_peer']['sha256']
r,p,m=authority('driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()},root_extra={'checked_files':claim});changed=copy.deepcopy(cp);changed['binder_parameters']['driver_root']=r;changed['binder_parameters']['driver_peer']=p
consistent,consistentreport=n['build_capture_builder'](changed,m)
check('consistent later declared pins preserve exact generated source',consistent==cf)
ledger=n['Metadata']({});unread=n['C']+'/fictional-unread-metadata.json';ledger.claim(unread,'1'*64)
check('declared ledger performs no read and adds no checked metadata',ledger.checked=={}and ledger.declared=={unread:'1'*64})
ledger.claim(unread,'1'*64);rejects('conflicting declarations without physical read',lambda:ledger.claim(unread,'2'*64),'conflicting declared clearance pins')
ledger=n['Metadata'](metadata);ledger.raw(dp['planner_peer']);rejects('declared map conflicts with previously authenticated metadata',lambda:ledger.claim(dp['planner_peer']['path'],'0'*64),'declaration conflicts with authenticated metadata')
ledger=n['Metadata'](metadata);ledger.claim(dp['planner_peer']['path'],'0'*64);rejects('later authenticated read conflicts with prior declaration',lambda:ledger.raw(dp['planner_peer']),'read conflicts with declared clearance pin')
result={'schema':'promotion_v13_retry_staged_source_tests_v1','source':ref(str(source),raw),'check_count':len(checks),'checks':checks,'semantic_rejection_count':len(negative),'rejections':negative,'source_tests_passed':True,'fictional_in_memory_authority_only':True,'fictional_selection_count':len(pins),'ordinary_proof_jobs':13,'output_buffers_written_to_target_paths':False,'source_only':True,**F}
with(O/'staged03-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('checks','rejections')},sort_keys=True))
