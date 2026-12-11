"""Final Driver V5 source reconstruction and finite closure review; no runtime entrypoints."""
import ast,copy,datetime,hashlib,json,math,re,stat,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v5';B=H.with_name('persistent-string-promotion-final-boundary-review-source-v4');O=Path(__file__).parent;checked={};checks=[]
large={str(E/'persistent-string-promotion-boundary-preparation-v9/input-inventory.json'):18683999,str(E/'persistent-string-promotion-boundary-preparation-v9/first-pass.jsonl'):13510852,str(E/'persistent-string-promotion-boundary-preparation-v9/second-pass.jsonl'):13510852,str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'):2679584}
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def read(p,h=None):
 p=Path(p);s=p.lstat();limit=32*2**20 if str(p)in large else 16*2**20;check('bounded source/metadata '+str(p),p.is_relative_to(C)and p.suffix in('.json','.jsonl','.py','.md','.txt')and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=limit)
 if str(p)in large:check('same authorized retained metadata size '+str(p),s.st_size==large[str(p)])
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();check('hash '+str(p),h is None or d==h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def byref(d):return doc(d['path'],d['sha256'])
def reject(n,f):
 try:f()
 except(ValueError,TypeError,KeyError,AssertionError):checks.append(n)
 else:raise AssertionError('accepted '+n)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(s):return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def selected(s,names):
 body=[n for n in ast.parse(s).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign))or isinstance(n,ast.FunctionDef)and n.name in names];ns={};exec(compile(ast.Module(body=body,type_ignores=[]),'<selected pure final source>','exec'),ns);return ns
manifest=doc(H/'manifest.json','8c83cd295d06c06a4d4aaa89f4faea5bc5633ef67ab9a0848e518a46e5f8b696');freeze=doc(H/'freeze.json','17920614c7148d5c36401de4b2d63f73d1971b47ee17b80f5e6c959255ff1343');context=doc(H/'concrete-source-context.json','39e6e9921a513394babced5f5dfbce7b6248e6bdbc2c9ac2e56c6f2a26806c00')
check('39 author source/metadata controls',manifest['file_count']==len(manifest['files'])==39 and freeze['manifest']['sha256']==checked[str(H/'manifest.json')]and freeze['context']['sha256']==checked[str(H/'concrete-source-context.json')])
for p,h in manifest['files'].items():read(p,h)
generation=doc(H/'source-generation.json',manifest['files'][str(H/'source-generation.json')]);p=doc(H/'parameters.resolved.json','63dfd8d3dbf2adb3b847736b189b40eda6a516064a63a1752800e78d4328f71c');refs=p['descriptors'];metadata={}
for k,d in refs.items():
 b=read(d['path'],d['sha256'])
 if Path(d['path']).suffix=='.json':metadata[k]=json.loads(b)
generator=read(H/'build-source.py','aa461bd13c087fa43195df04fd4c1da60f43b5e1168d8fc56543884e8fce3d19').decode();g=selected(generator,{n.name for n in ast.parse(generator).body if isinstance(n,ast.FunctionDef)}-{'main','source_read'})
base={n:read(B/n,h)for n,h in g['BASELINES'].items()};files,conservation=g['render'](p,base,metadata)
check('pure renderer only no entrypoints',all(k not in g for k in ['main','source_read']))
for n,b in files.items():check('exact final reconstructed '+n,read(H/n)==b)
check('generation exact seven output map',generation['files']=={str(H/n):hashlib.sha256(b).hexdigest()for n,b in files.items()})
source=read(H/'review.py','49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920').decode();old=base['review.py'].decode();f0,f1=defs(old),defs(source);check('same22 definition names',set(f0)==set(f1)and len(f1)==22)
for k in f0:check('definition exact conservation '+k,f1[k]==(f0[k].replace('8192','16384')if k in ['capsule_pins','main']else f0[k]))
a0,a1=assignments(old),assignments(source);changed={k for k in a0 if ast.dump(a0[k])!=ast.dump(a1[k])};allowed={'HERE','CAPSULE','ROOT_REVIEW','OUT','GATE','SOURCES','REQUIRED_CONTROL_PINS','ROOT_PREPARATION_ACCEPTANCE'};check('exact8 changed module assignments',set(a0)==set(a1)and changed==allowed)
def normalize(s):
 t=ast.parse(s)
 for n in t.body:
  if isinstance(n,ast.FunctionDef)and n.name in ['capsule_pins','main']:
   for v in ast.walk(n):
    if isinstance(v,ast.Constant)and type(v.value)is int and v.value==16384:v.value=8192
 return ast.dump(ast.Module(body=[n for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in allowed)],type_ignores=[]))
check('all other module AST conserved',normalize(source)==normalize(old))
local=read(H/'canonical_capture.py','7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4').decode();localold=read(E/'persistent-string-promotion-final-boundary-review-source-v1/canonical_capture.py','c2554ee9dc33e1b367f7f2820c0a5ce18e638a730c4076b2c9e657147119a5eb').decode();check('local reader exact one count literal only',localold.count('MAX_FILES=8192')==1 and local==localold.replace('MAX_FILES=8192','MAX_FILES=16384')and defs(local)==defs(localold)and len(defs(local))==7)
lc=selected(local,{'need','validate_map'});check('local reader byte caps unchanged',(lc['MAX_FILES'],lc['MAX_FILE_BYTES'],lc['MAX_TOTAL_BYTES'])==(16384,256*2**20,2*2**30))
closure=doc(H/'writer-closure-requirements.json','b20f995363fde3ebfb42e3aa94740c1a75763f5a086c3baf04e7474ab2bc1319');writer=metadata['writer_root'];check('full exact65 writer root map',len(writer['checked_files'])==65 and closure['required_writer_root_checked_files']==writer['checked_files']and closure['required_writer_root_source_review']==refs['writer_root']and closure['root_source_context_entries']==65)
for path,h in writer['checked_files'].items():read(path,h)
ctxrefs=context['accepted_capture_and_review_context'];postroot=byref(ctxrefs['post_root_source_review']);accept=byref(ctxrefs['accepted_capture']);check('finite post43/capture29 maps',len(postroot['checked_files'])==43 and len(accept['checked_files'])==29)
required={}
for label,m in [('writer65',writer['checked_files']),('writerfixed',closure['fixed_source_control_pins']),('capture29',accept['checked_files']),('post43',postroot['checked_files']),('explicit',{d['path']:d['sha256']for d in ctxrefs.values()})]:
 for path,h in m.items():check('context no conflicts '+label+path,path not in required or required[path]==h);required[path]=h
check('exact132 context union',required==context['required_root_driver_clearance_context_pins']and len(required)==context['required_context_count']==132)
for path,h in required.items():read(path,h)
prioractual=doc(C/'persistent-string-promotion-boundary-preparation-independent-actual-review-v7.json','af0c1dfefbf22d5f396efdf7e5a8bffffbcde180be162d887ecc5447bd8dfbf6');check('accepted capture context joins independent metadata acceptance',prioractual['actual_capture_metadata_review_passed']is True and prioractual['root_actual_acceptance']==ctxrefs['accepted_capture']and prioractual['preparation_result']==ctxrefs['accepted_preparation']and prioractual['history']==ctxrefs['accepted_history'])
contract=doc(H/'CONTRACT.json');capsule=doc(H/'capsule-template.json');command=doc(H/'command-template.json');terminal=doc(H/'terminal-collection-contract.json')
check('three inert contract actual anchors',all(contract[k]is None for k in ['actual_capsule_hash','actual_capture_acceptance_hash','actual_prepared_history_hash']))
check('inert20-field capsule',len(capsule)==20 and capsule['recorded_utc']is None and capsule['input_refs']=={} and all(capsule[k]is False for k in ['all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized','proof_acceptance','full_port_complete']))
check('concrete actual hashes context only',context['actual_accepted_prepared_hash_is_recorded_only_in_this_context']is True and capsule['original_preparation']['sha256']is None and capsule['preparation_collection']['sha256']is None and capsule['preparation_outcome']['sha256']is None)
check('exact9argv loader handoff',len(command['argv'])==9 and command['argv'][8]is None and command['argv'][5:8]==[str(H/'review.py'),checked[str(H/'review.py')],checked[str(H/'review.py')]]and command['argv'][:5]==json.loads(base['command-template.json'])['argv'][:5])
check('full timed terminal protocol',len(terminal['collection_fields'])==11 and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
# Actual selected pure count and source-closure interfaces, with fictional maps only.
w=selected(source,{'need','exact','sha','ref','source_ref','integer','capsule_pins','source_clearance'});mat=read(refs['builder']['path'],refs['builder']['sha256']).decode();mb=selected(mat,{'require','exact','descriptor','utc','false'})
check('physical and entrypoint functions absent',all(k not in w for k in ['main','load_sources','verify_scan','replay_preparation'])and 'Capture'not in lc)
modules={'builder':mb,'capture':lc};h='a'*64;basepins={str(v[0]):v[1]for v in w['SOURCES'].values()};basepins.update(w['BOOTSTRAP_SOURCES']);basepins.update(w['REQUIRED_CONTROL_PINS']);basepins.update({str(w['SELF']):checked[str(H/'review.py')],str(w['ROOT_REVIEW']):h,str(w['ROOT_PREPARATION_ACCEPTANCE']):h})
def capfixture(count):
 pins=dict(basepins)
 for i in range(count-len(pins)):pins[str(R/'fictional-driver-v5'/str(i))]=h
 cap=copy.deepcopy(capsule);cap.update(recorded_utc='2026-12-11T00:00:00+00:00',input_refs=pins,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,root_source_review=w['ref'](w['ROOT_REVIEW'],h))
 for k in ['original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence']:cap[k]=w['ref'](w['SELF'],checked[str(H/'review.py')])
 return cap
for count in [len(basepins),8190,8191,13200,16382]:
 cap=capfixture(count);got=w['capsule_pins'](cap,'b'*64,checked[str(H/'review.py')],modules);check('capsule reserve boundary '+str(count),len(got)==count+1 and got[str(w['CAPSULE'])]=='b'*64)
for count in [16383,16384,16385]:reject('capsule leaves report slot '+str(count),lambda:w['capsule_pins'](capfixture(count),'b'*64,checked[str(H/'review.py')],modules))
for count in [1,16384]:check('local map inclusive count '+str(count),len(lc['validate_map']({str(R/'fictional-driver-map'/str(i)):h for i in range(count)}))==count)
reject('local map overcount',lambda:lc['validate_map']({str(R/'fictional-driver-map'/str(i)):h for i in range(16385)}))
cap=capfixture(len(basepins));review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':{**basepins,**writer['checked_files']}};pins={**review['checked_files']};w['source_clearance'](review,checked[str(H/'review.py')],pins,modules);checks.append('complete actual65 writer closure through source_clearance')
for key in writer['checked_files']:
 bad=dict(pins);del bad[key];reject('missing writer context refused '+key,lambda:w['source_clearance'](review,checked[str(H/'review.py')],bad,modules))
for path in [str(w['CAPSULE']),str(w['REPORT']),str(w['GATE']),str(w['OUT']/'fictional-output.json')]:
 bad=copy.deepcopy(cap);bad['input_refs'][path]=h;reject('output cycle refusal '+path,lambda:w['capsule_pins'](bad,'b'*64,checked[str(H/'review.py')],modules))
main=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main');calls=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need'and len(n.args)==2 and isinstance(n.args[1],ast.Constant)and n.args[1].value=='unchanged final gate input caps including report'];check('unique final report cap predicate',len(calls)==1);code=compile(ast.Expression(calls[0]),'<exact final report cap>','eval')
for count,ok in [(16382,True),(16383,True),(16384,False)]:
 ns={**w,'pins':{i:h for i in range(count)},'report_raw':b'x','capture':types.SimpleNamespace(total=2*2**30-1)}
 if ok:eval(code,ns);checks.append('final report total count '+str(count))
 else:reject('final report overcount',lambda:eval(code,ns))
ns['pins']={1:h};ns['capture'].total=2*2**30;reject('final report unchanged2GiB byte cap',lambda:eval(code,ns))
for k in refs:
 bad=copy.deepcopy(p);bad['descriptors'][k]['sha256']=None;reject('unresolved component refused '+k,lambda:g['validate_parameters'](bad))
for name,chunk in [('source-generation-tool-return.json','d54722'),('freeze-tool-return.json','fefc88')]:
 d=doc(H/name);check('author exact terminal '+name,d['chunk_id']==chunk and type(d['exit_code'])is int and d['exit_code']==0)
read(__file__)
result={'schema':'persistent_string_promotion_driver_v5_independent_concrete_source_checks_v1','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'source':{'path':str(H/'review.py'),'sha256':checked[str(H/'review.py')]},'changed_assignments':sorted(changed),'unchanged_definitions':20,'count_only_changed_functions':['capsule_pins','main'],'local_capture_unchanged_definitions':7,'writer_root_checked_map_rehashed':65,'full_context_union_reconstructed_and_rehashed':132,'full_context_required_pins':required,'scope':'Exact frozen generator reconstruction and module/definition conservation; complete65 writer source-root map plus finite132 context union including explicitly bounded previously reviewed actual metadata. Pure count/source-closure predicates with fictional maps only. No runtime driver, physical payload map, process scan, capture, prepare, issuer, compiler or gate invoked.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'status':'passed','checks':len(checks),'checked_files':len(checked),'result_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
