"""Pure staged API tests. Fictional driver/binder reviews exist only in memory."""
import ast,copy,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=R/'verification/cloud/evidence/persistent-string-promotion-v13-d12-binding-capture-retarget-source-v1'
source=O/'build.draft02.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='69140f1e210f403bbba9550c9eefc31084fd03e53e3633a6ac7d9e44bb9396ea'
g={'__name__':'_pure_D12_retarget_test','__file__':str(source)};exec(compile(raw,str(source),'exec'),g)
checks=[];negative=[];guard_events=[];guard_active=False
def audit(event,args):
 if guard_active and(event in {'open','exec','import','os.listdir','os.scandir','os.system','subprocess.Popen','socket.__new__'}or event.startswith('os.spawn')):
  guard_events.append(event);raise AssertionError('pure stage attempted '+event)
sys.addaudithook(audit)
def need(x,label):
 assert x,label;checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p,b):return {'path':p,'sha256':sha(b)}
metadata={}
for d in [*g['FIXED'].values(),g['MAT'],{'path':g['MAT_ROOT'],'sha256':'ad3dc387a9e1be4544c11e86cf0f50ef6f940cdf323eb10ce132c010c8e67400'},{'path':g['MAT_PEER'],'sha256':'87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149'}]:
 p=Path(d['path']);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.suffix in {'.py','.json'}
 with p.open('rb')as f:b=f.read(16*2**20+1)
 assert len(b)==s.st_size and sha(b)==d['sha256'];metadata[d['path']]=b
fixed_input_pins={p:{'sha256':sha(b),'bytes':len(b)}for p,b in metadata.items()}
def call(name,p,m):
 global guard_active
 guard_active=True
 try:return g[name](p,m)
 finally:guard_active=False
def rejection(name,p,m,label):
 try:call(name,p,m)
 except (ValueError,KeyError,TypeError,OverflowError,SyntaxError):negative.append(label);return
 raise AssertionError('accepted invalid input: '+label)
def put(m,p,d):
 b=enc(d);m[p]=b;return ref(p,b)
def fictional_pair(m,kind,source_ref):
 pp=g['C']+'/evidence/fictional-D12-'+kind+'-source-peer.json';rp=g['C']+'/fictional-D12-'+kind+'-source-root.json'
 common={'schema':'unissued_fictional_source_clearance_fixture_v1','source_review_passed':True,'blocking_findings':[],'recorded_utc':'2000-01-01T00:00:00+00:00',**g['FALSE']}
 peer={**common,'reviewer':'unissued_fictional_fixture','checked_files':{source_ref['path']:source_ref['sha256']}}
 peer_ref=put(m,pp,peer)
 root={**common,'issuer':'root','independent_source_review':peer_ref,'checked_files':{source_ref['path']:source_ref['sha256'],pp:peer_ref['sha256']}}
 return put(m,rp,root),peer_ref
def fixture():
 m=copy.deepcopy(metadata);driver=b'# UNISSUED FICTIONAL DRIVER SOURCE FIXTURE; never executed.\n';m[g['DRIVER']]=driver;dr=ref(g['DRIVER'],driver)
 root,peer=fictional_pair(m,'driver',dr)
 bp={'schema':'promotion_v13_D12_binder_source_retarget_parameters_v1','driver':dr,'driver_root':root,'driver_peer':peer,**g['FALSE']}
 binder_files,binder_report=call('build_binder',bp,m);binder=binder_files[g['BINDER']];m[g['BINDER']]=binder;br=ref(g['BINDER'],binder)
 root,peer=fictional_pair(m,'binder',br)
 proposal=json.loads(m[g['FIXED']['old_proposal']['path']]);choice=json.loads(m[g['FIXED']['choice']['path']]);proposal['paths']=copy.deepcopy(choice['paths']);proposal_ref=put(m,choice['chosen_proposal_path'],proposal)
 p={'schema':'promotion_v13_D12_capture_builder_retarget_parameters_v1','binder_parameters':bp,'binder':br,'binder_root':root,'binder_peer':peer,'path_proposal':proposal_ref,'materializer_root':ref(g['MAT_ROOT'],m[g['MAT_ROOT']]),'materializer_peer':ref(g['MAT_PEER'],m[g['MAT_PEER']]),**g['FALSE']}
 return p,m,binder_report
def mutate_review(p,m,kind,side,fn):
 q=p['binder_parameters']if kind=='driver'else p
 prefix={'driver':'driver','binder':'binder','mat':'materializer'}[kind];rk=prefix+'_root';pk=prefix+'_peer';key=rk if side=='root'else pk
 old=q[key];d=json.loads(m[old['path']]);fn(d);q[key]=put(m,old['path'],d)
 if side=='peer':
  rd=json.loads(m[q[rk]['path']]);rd['independent_source_review']=copy.deepcopy(q[pk])
  if q[pk]['path']in rd['checked_files']:rd['checked_files'][q[pk]['path']]=q[pk]['sha256']
  q[rk]=put(m,q[rk]['path'],rd)
def defs(b):
 text=b.decode();return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def value(b,name):
 n=next(n for n in ast.parse(b).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets));return ast.literal_eval(n.value)
def independent_replace(b,values):
 text=b.decode()
 for name,v in values.items():
  n=next(n for n in ast.parse(text).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets));segment=ast.get_source_segment(text,n.value)
  start=sum(len(x)for x in text.splitlines(keepends=True)[:n.lineno-1])+n.col_offset
  line_prefix=ast.get_source_segment(text,n).split('=',1)[0]+'='
  local=text[start:];at=local.find(segment,len(line_prefix));assert at>=0
  text=text[:start+at]+repr(v)+text[start+at+len(segment):]
 return text.encode()

p,m,binder_report=fixture();bp=p['binder_parameters'];bf,br=call('build_binder',bp,m);cf,cr=call('build_capture_builder',p,m)
need(set(bf)=={g['BINDER']}and set(cf)=={g['KNOWN'],g['CAPTURE_BUILDER']},'exact one/two held source outputs')
oldb=metadata[g['FIXED']['binder']['path']];oldc=metadata[g['FIXED']['capture']['path']];newb=bf[g['BINDER']];newc=cf[g['CAPTURE_BUILDER']]
need(newb==independent_replace(oldb,{'D':g['D12'],'DRIVER':bp['driver']}),'independent complete binder literal prediction')
need(defs(oldb)==defs(newb)and len(defs(newb))==15,'all fifteen binder definition bytes conserved')
known=json.loads(cf[g['KNOWN']]);oldknown=json.loads(metadata[g['FIXED']['known']['path']]);expected=copy.deepcopy(oldknown)
expected['dependencies'].update(materializer=g['MAT'],materializer_root_review=p['materializer_root'],materializer_peer_review=p['materializer_peer'])
need(known==expected and set(known)==set(oldknown),'exact three MAT dependency edits and unrelated parameter preservation')
need(known['dependencies']['physical_selection']is None,'physical selection stays unissued/inert')
fixed=value(oldc,'FIXED');fixed.update(binder=p['binder'],binder_peer=p['binder_peer'],known_parameters=ref(g['KNOWN'],cf[g['KNOWN']]),path_proposal=p['path_proposal'])
choice=json.loads(m[g['FIXED']['choice']['path']]);companion=json.loads(m[g['FIXED']['companion']['path']])
expectedc=independent_replace(oldc,{'D':g['D12'],'CAPTURE':str(Path(choice['paths']['capture']['SELF']).parent),'ROOT_LAUNCH':companion['ROOT_LAUNCH'],'ACCEPTANCE_CONTRACT':companion['ACCEPTANCE_CONTRACT'],'FIXED':fixed})
need(newc==expectedc,'independent complete capture source literal prediction')
need(defs(oldc)==defs(newc)and len(defs(newc))==14,'all fourteen capture definitions conserved')
need(ast.dump(next(n for n in ast.parse(oldc).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='BASELINES'for t in n.targets)),include_attributes=False)==ast.dump(next(n for n in ast.parse(newc).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='BASELINES'for t in n.targets)),include_attributes=False),'all six capture baseline declarations conserved')
need(value(newb,'SESSIONS')==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'all thirteen sessions including genuine null retained')
need(value(newc,'FIXED')['downstream']==g['FIXED']['downstream'],'generic downstream source unchanged')
need('len(terminal[\'collection_fields\'])==11'in defs(newc)['derive_templates']and "len(acceptance['exact_fields'])==24"in defs(newc)['derive_templates'],'full11 and closed24 source predicates preserved')
for result in (br,cr):need(all(result[k]is False for k in ['binding_or_history_generation_called','capture_packet_build_called','operational_source_imported_or_executed','canonical_sources_or_controls_written','root_assertion_or_timestamp_or_session_issued','runtime_admission',*g['FALSE']]),'source reports retain all false authority/call flags')
for name,params in [('build_binder',g['pending_parameters']()['binder']),('build_capture_builder',g['pending_parameters']()['capture_builder'])]:rejection(name,params,m,'pending descriptor NULLs fail '+name)
for key in cr['checked_source_metadata']:
 missing=copy.deepcopy(m);missing.pop(key);rejection('build_capture_builder',p,missing,'missing consumed source '+key)
 corrupt=copy.deepcopy(m);corrupt[key]=corrupt[key]+b'\n';rejection('build_capture_builder',p,corrupt,'wrong hash consumed source '+key)
for level in ['capture','binder']:
 for key in ['unknown',*g['FALSE']]:
  q=copy.deepcopy(p);target=q if level=='capture'else q['binder_parameters'];target[key]=True
  rejection('build_capture_builder',q,m,'closed/false '+level+' '+key)
for key in ['binder','materializer_root','materializer_peer','path_proposal']:
 for bad in [None,{'path':p[key]['path'],'sha256':None},{'path':'/tmp/foreign.json','sha256':'a'*64},{**p[key],'extra':0}]:
  q=copy.deepcopy(p);q[key]=bad;rejection('build_capture_builder',q,m,'descriptor '+key+' '+repr(bad))
for key in ['driver','driver_root','driver_peer']:
 q=copy.deepcopy(p);q['binder_parameters'][key]={'path':'/tmp/foreign.json','sha256':'a'*64};rejection('build_capture_builder',q,m,'foreign driver role '+key)
for kind in ['driver','binder','mat']:
 for side in ['root','peer']:
  for field,bad in [('source_review_passed',False),('source_review_passed',1),('blocking_findings',['blocked']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True)]:
   q=copy.deepcopy(p);n=copy.deepcopy(m);mutate_review(q,n,kind,side,lambda d,f=field,v=bad:d.__setitem__(f,v));rejection('build_capture_builder',q,n,'review '+kind+' '+side+' '+field+' '+repr(bad))
 for field in ['self','peer_selects_root','wrong_join','source_missing']:
  q=copy.deepcopy(p);n=copy.deepcopy(m);params=q['binder_parameters']if kind=='driver'else q;prefix={'driver':'driver','binder':'binder','mat':'materializer'}[kind];rk=prefix+'_root';pk=prefix+'_peer';sp=q['binder_parameters']['driver']['path']if kind=='driver'else(g['BINDER']if kind=='binder'else g['MAT']['path'])
  if field=='self':mutate_review(q,n,kind,'root',lambda d:d['checked_files'].__setitem__(params[rk]['path'],'a'*64))
  elif field=='peer_selects_root':mutate_review(q,n,kind,'peer',lambda d:d['checked_files'].__setitem__(params[rk]['path'],params[rk]['sha256']))
  elif field=='wrong_join':mutate_review(q,n,kind,'root',lambda d:d['independent_source_review'].__setitem__('sha256','a'*64))
  else:mutate_review(q,n,kind,'peer',lambda d:d['checked_files'].pop(sp))
  rejection('build_capture_builder',q,n,'review cycle/join '+kind+' '+field)
for side in ['root','peer']:
 for field in ['schema','source','compiler_launch_authorized']:
  q=copy.deepcopy(p);n=copy.deepcopy(m);bad='wrong_schema'if field=='schema'else({'path':g['MAT']['path'],'sha256':'a'*64}if field=='source'else True)
  mutate_review(q,n,'mat',side,lambda d:d.__setitem__(field,bad));rejection('build_capture_builder',q,n,'MAT-specific '+side+' '+field)
for target in [g['BINDER'],g['CAPTURE_BUILDER'],g['KNOWN'],g['D12']+'/boundary-bindings.draft.json',g['D12']+'/history-selection.json',g['D12']+'/source-resolution-observation-v1/declaration.json',choice['paths']['capture']['SELF'],choice['paths']['capture']['REQUEST'],choice['paths']['capture']['RUNNER_REVIEW'],choice['paths']['capture']['ATTEMPT']+'/outcome.json',companion['ROOT_LAUNCH']+'/tool-terminal-collection.json',companion['ACCEPTANCE_CONTRACT']]:
 q=copy.deepcopy(p);n=copy.deepcopy(m);mutate_review(q,n,'driver','root',lambda d:d['checked_files'].__setitem__(target,'a'*64));rejection('build_capture_builder',q,n,'dependent output declared '+target)
for target in [g['FIXED']['choice']['path'],g['FIXED']['binder']['path'],p['binder_root']['path'],p['binder_peer']['path'],g['MAT_ROOT'],g['MAT_PEER']]:
 q=copy.deepcopy(p);n=copy.deepcopy(m);mutate_review(q,n,'driver','root',lambda d:d['checked_files'].__setitem__(target,'a'*64));rejection('build_capture_builder',q,n,'cross-stage stale map claim '+target)
 q=copy.deepcopy(p);n=copy.deepcopy(m);h=sha(m[target]);mutate_review(q,n,'driver','root',lambda d:d['checked_files'].__setitem__(target,h));out,rep=call('build_capture_builder',q,n);need(out==cf,'consistent cross-stage declaration accepted '+target)
for text in [b'{"issuer":"root","issuer":"root"}',b'{"bad":NaN}',b'{"bad":1e999}']:
 q=copy.deepcopy(p);n=copy.deepcopy(m);rp=q['binder_parameters']['driver_root']['path'];n[rp]=text;q['binder_parameters']['driver_root']=ref(rp,text);rejection('build_capture_builder',q,n,'strict rehashed JSON '+text.decode())
q=copy.deepcopy(p);n=copy.deepcopy(m);unused=g['C']+'/unreferenced_source_claim.json';mutate_review(q,n,'driver','root',lambda d:d['checked_files'].__setitem__(unused,'a'*64));out,rep=call('build_capture_builder',q,n)
need(out==cf and unused not in rep['checked_source_metadata'],'declared maps are not recursively read or selected')
n=copy.deepcopy(m);n[g['KNOWN']]=b'ignored unused held output buffer';out,rep=call('build_capture_builder',p,n)
need(out==cf and g['KNOWN']not in rep['checked_source_metadata'],'unused bounded buffer does not select a generated output')
need(not guard_events,'no I/O imports exec or process activity inside pure calls')
for node in ast.walk(ast.parse(raw)):
 if isinstance(node,ast.Call):
  name=node.func.id if isinstance(node.func,ast.Name)else node.func.attr if isinstance(node.func,ast.Attribute)else ''
  need(name not in {'open','exec','eval','compile','now','utcnow','time','sleep','system','Popen','read_bytes','write_bytes','stat','lstat'},'no operational API call in generator source '+name)
result={'schema':'promotion_v13_D12_source_retarget_author_regression_v1','selected_source':ref(str(source),raw),'checks':len(checks),'semantic_rejections':len(negative),'check_labels':checks,'negative_labels':negative,'actual_fixed_source_metadata':fixed_input_pins,'fictional_driver_and_binder_fixture_only':True,'fictional_positive_source_clearance_records_written':False,'emitted_source_modules_executed':False,'generated_binding_history_capture_or_request':False,'guard_events':guard_events,'fictional_held_output_descriptors':{p:{'sha256':sha(b),'bytes':len(b)}for p,b in {**bf,**cf}.items()},'actual_canonical_output_descriptors_issued':False,'runtime_admission':False,**g['FALSE']}
with (O/'regression.json').open('xb')as f:f.write(enc(result))
with (O/'PARAMETERS.pending.json').open('xb')as f:f.write(enc(g['pending_parameters']()))
print(json.dumps({'checks':len(checks),'semantic_rejections':len(negative),'regression_sha256':sha(enc(result)),'pure_api_only':True,'guard_events':guard_events,'actual_targets_written':False,'full_port_complete':False},sort_keys=True))
