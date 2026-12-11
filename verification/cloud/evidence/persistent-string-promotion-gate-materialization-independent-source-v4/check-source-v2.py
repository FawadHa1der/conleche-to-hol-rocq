"""Independent finite source/metadata and AST-selected fictional writer V4 checks."""
import ast, copy, datetime, hashlib, json, math, re, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v4';B=H.with_name('persistent-string-promotion-gate-materialization-source-v3');O=Path(__file__).parent
checked={};checks=[]
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append(name)
def read(path,expected=None):
 p=Path(path);s=p.lstat();check('bounded source/metadata '+str(p),p.is_relative_to(C) and p.suffix in('.py','.json','.md') and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*2**20)
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();check('source digest '+str(p),expected is None or h==expected);checked[str(p)]=h;return b
def doc(path,expected=None):return json.loads(read(path,expected))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
def rejected(name,call):
 try:call()
 except (ValueError,TypeError,KeyError):checks.append(name)
 else:raise AssertionError('accepted '+name)
manifest=doc(H/'manifest.json','7f3a53720976520772bd6a34b83f783edc702a40f5063f758ae60831b412500a')
freeze=doc(H/'freeze.json','dca6c7bac571a2fe26afca87087b68ef010055200e459b2a15771384c7d3d095')
check('author freeze binds exact manifest',freeze['manifest']['path']==str(H/'manifest.json') and freeze['manifest']['sha256']==checked[str(H/'manifest.json')])
sizes={}
for p,h in manifest['checked_files'].items():sizes[p]=len(read(p,h))
check('author exact38 source controls and sizes',manifest['file_count']==len(sizes)==38 and sizes==manifest['file_sizes'] and sum(sizes.values())==manifest['total_bytes'])
for d in manifest['selected_sources'].values():check('selected source is checked',checked.get(d['path'])==d['sha256'])
for name,chunk,code in [('generation-tool-return.json','bbcbbe',0),('candidate-test-tool-return.json','4d2dd3',0),('freeze-tool-return.json','3d6c43',0),('generation-attempt01-tool-return.json','d18078',1)]:
 d=doc(H/name);t=d['tool_result'];check('exact author dispatch '+name,set(d)=={'tool','arguments','tool_result'} and d['tool']=='exec_command' and d['arguments']['workdir']==str(R) and t['chunk_id']==chunk and type(t['exit_code'])is int and t['exit_code']==code)
 if code==0:
  out=json.loads(t['output']);check('author false completion '+name,out['full_port_complete']is False)
  if name=='generation-tool-return.json':check('generation exact selected bytes',out['source']==manifest['selected_sources']['materialize.py'])
  if name=='candidate-test-tool-return.json':check('55 retained author checks',out['checks']==55 and out['result_sha256']==checked[str(H/'candidate-test-results.json')])
  if name=='freeze-tool-return.json':check('actual frozen manifest/hash',out['manifest']['sha256']==checked[str(H/'manifest.json')] and out['freeze']['sha256']==checked[str(H/'freeze.json')])
source=read(H/'materialize.py','0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546').decode();old=read(B/'materialize.py','9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92').decode()
prior=doc(C/'persistent-string-promotion-gate-materialization-independent-source-review-v3.json','5bf9d6955d945b0c54cb995d7ece5feb2bac32e4f36535fd2b554d3377d7d7af')
design=doc(C/'persistent-string-promotion-v12-count-adjustment-independent-design-review-v1.json','8e39453415c1c902a895ad9daa618c7d057d1b294d71e7fb4cc2a22b9b1cebdc')
check('historical V3 source clearance retained',prior['source_review_passed']is True and prior['checked_files'][str(B/'materialize.py')]==checked[str(B/'materialize.py')])
def assignments(s):return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def definitions(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a0,a1=assignments(old),assignments(source);f0,f1=definitions(old),definitions(source)
expected={'SELF','ATTEMPT','REQUEST','ROOT_REVIEW','CAPSULE','REPORT','PREPARATION_ACCEPTANCE','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION','DEST','MAX_FILES','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA'}
changed={k for k in a0 if ast.dump(a0[k])!=ast.dump(a1[k])};check('exact15 changed assignments',set(a0)==set(a1) and changed==expected)
check('same32 definitions',set(f0)==set(f1) and len(f1)==32)
for k in f0:check('function conservation '+k,f1[k]==(f0[k].replace('finite8192 input map','finite16384 input map') if k=='preflight' else f0[k]))
def strip(s):return ast.dump(ast.Module(body=[n for n in ast.parse(s).body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in expected)],type_ignores=[]))
check('all remaining module AST identical',strip(old)==strip(source.replace('finite16384 input map','finite8192 input map')))
config=doc(H/'source-parameters.resolved.json');pending=doc(H/'source-parameters.template.json');generation=doc(H/'source-generation.json');p=config['writer_parameters']
check('exact configured15 assignments',set(p)==expected)
pure={'need','exact','ref','digest','encode','envelope','utc_time','strict_json','descriptor','source_review','no_proof','map_ref','canonical_input','derive_final_map','validate_request','validate_attestations','request_chronology','preflight','compare_prepared'}
selected=[n for n in ast.parse(source).body if isinstance(n,ast.Assign) or (isinstance(n,ast.FunctionDef) and n.name in pure)]
w={'Path':Path,'json':json,'hashlib':hashlib,'re':re,'math':math,'datetime':datetime};exec(compile(ast.Module(body=selected,type_ignores=[]),'<selected pure writer V4>','exec'),w)
check('no runtime functions selected',all(k not in w for k in ['main','read_leaf','inspect_leaf','load_materializer','save','write_bytes','absent']))
for k,v in p.items():check('literal parameter '+k,w[k]==(Path(v) if isinstance(w[k],Path) else v))
check('new count and unchanged byte ceilings',(w['MAX_FILES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(16384,268435456,2147483648))
check('both count consumers precise',"0<len(pins)<=MAX_FILES-2" in f1['derive_final_map'] and "0<len(pins)<=MAX_FILES" in f1['preflight'])
check('count sites only expected',[(n.name,sum(isinstance(x,ast.Name) and x.id=='MAX_FILES' for x in ast.walk(n))) for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and any(isinstance(x,ast.Name) and x.id=='MAX_FILES' for x in ast.walk(n))]==[('derive_final_map',1),('preflight',1)])
resolved=copy.deepcopy(pending);resolved['writer_parameters']['MATERIALIZER_SHA']=p['MATERIALIZER_SHA'];resolved['writer_parameters']['MATERIALIZER_REVIEW_SHA']=p['MATERIALIZER_REVIEW_SHA'];resolved['guard_command_template']['sha256']=config['guard_command_template']['sha256'];check('only3 pending static SHA resolutions',resolved==config)
check('future runtime anchors remain null',len(config['future_actual_anchors'])==7 and all(v['sha256']is None for v in config['future_actual_anchors'].values()))
dc=config['future_driver_source_context'];check('driver is future noncircular context',dc['required_before_writer_source_generation']is False and dc['clearance_claimed']is False and all(dc[k]['sha256']is None for k in ['source','root_source_review','independent_source_review']))
check('generation no invented future hashes',generation['future_runtime_hashes_embedded']is False and generation['future_driver_source_clearance_claimed']is False)
mr=doc(w['MATERIALIZER_REVIEW'],'054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0');mp=doc(C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json','aee31fc0a3bb8f63c88936a1618fcae4a9aa0612081b8b27ecbbed911765a4da')
mat=read(w['MATERIALIZER'],'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode();ms=ast.literal_eval(assignments(mat)['SOURCES'].value)
check('exact MAT7 root/peer binding',mr['source']==ref(w['MATERIALIZER']) and mr['independent_source_review']==ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json') and mr['source_review_passed']is True and mp['source_review_passed']is True and mr['blocking_findings']==mp['blocking_findings']==[])
for d in [mr,mp]:check('MAT review checked final source',d['checked_files'][str(w['MATERIALIZER'])]==w['MATERIALIZER_SHA'])
memory=next(n for n in ast.parse(mat).body if isinstance(n,ast.ClassDef) and n.name=='Memory');check('exact independently reviewed MAT7 Memory slice',hashlib.sha256(ast.get_source_segment(mat,memory).encode()).hexdigest()=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192')
for k in ['plan','guard','outer','helper','source_migration','source_root','source_peer']:
 path,h=ms[k];read(path,h);check('MAT selected component bound by root and peer '+k,mr['checked_files'].get(path)==h and mp['checked_files'].get(path)==h)
out_node=assignments(mat)['OUTPUT'].value;check('MAT7 exact output path AST',isinstance(out_node,ast.BinOp) and isinstance(out_node.op,ast.Add) and isinstance(out_node.left,ast.Name) and out_node.left.id=='E' and ast.literal_eval(out_node.right)=='/persistent-string-promotion-boundary-bindings-v7' and str(E)+ast.literal_eval(out_node.right)==str(w['DEST']))
for name in ['command-template.json','root-request-template.json','terminal-collection-contract.json']:
 before=doc(B/name);after=doc(H/name);expected_doc=copy.deepcopy(before)
 if name=='command-template.json':expected_doc['argv'][5]=str(H/'materialize.py');expected_doc['argv'][6]=expected_doc['argv'][7]=checked[str(H/'materialize.py')];expected_doc['root_request_path']=str(w['REQUEST'])
 elif name=='root-request-template.json':expected_doc['source']=ref(H/'materialize.py')
 else:expected_doc['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v7/tool-terminal-collection.json');expected_doc['outcome_path']=str(w['ATTEMPT']/'outcome.json')
 check('exact template delta '+name,after==expected_doc)
cmd=doc(H/'command-template.json');guard=doc(H/'guard-command-template.json');terminal=doc(H/'terminal-collection-contract.json');rt=doc(H/'root-request-template.json')
check('closed9 writer handoff',len(cmd['argv'])==9 and [i for i,v in enumerate(cmd['argv'])if v is None]==[8] and cmd['argv'][5:8]==[str(w['SELF']),checked[str(w['SELF'])],checked[str(w['SELF'])]])
check('exact same isolated loader',cmd['argv'][:5]==guard['argv'][:5] and 'sys.argv=[p,*sys.argv[3:]]' in cmd['argv'][4] and 'dont_inherit=True,optimize=0' in cmd['argv'][4])
check('main exact source/request argv interface',"need(len(sys.argv)==3,'source SHA and root request SHA required');source_sha,request_sha=sys.argv[1:]" in f1['main'])
check('guard template byte identical V12',read(H/'guard-command-template.json')==read(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'))
check('guard exact source and output',guard['argv'][5:7]==list(ms['guard']) and guard['argv'][7]==str(w['GATE']) and guard['argv'][8]is None)
check('strict timed full11 retained',len(terminal['collection_fields'])==11 and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'] and terminal['terminal_exit_code_required']==0)
contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json','c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
check('selected V9 exact24-field contract',set(contract['exact_fields'])==set(w['PREPARATION_ACCEPTANCE_FIELDS'].split()) and len(contract['exact_fields'])==24 and contract['future_record_path']==str(w['PREPARATION_ACCEPTANCE']) and contract['history_path']==str(w['HISTORY']) and contract['preparation_result_path']==str(w['DEST']/'preparation-result.json'))
check('future request inert',all(rt[k]is False for k in ['late_gate_utc_after_capture_authorized','no_intervening_command_jobs','one_shot','serial_slot_assigned','proof_acceptance','full_port_complete']) and all(rt[k]is None for k in ['issued_utc','root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance']))
for k in ['execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('inert generation '+k,generation[k]is False)
# All following payload-like strings and maps are fictional and stay in memory.
D='a'*64;CP=w['ref'](w['CAPSULE'],'b'*64);RP=w['ref'](w['REPORT'],'c'*64)
def fixture(count):
 pins={str(R/'fictional-writer-v4'/str(i)):D for i in range(count)};one=w['ref'](str(R/'fictional-writer-v4'/'0'),D)
 cap={k:None for k in w['CAPSULE_FIELDS'].split()};cap.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',input_refs=pins,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False)
 for k in ['source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence']:cap[k]=copy.deepcopy(one)
 report={k:None for k in w['BOUNDARY_FIELDS'].split()};report.update(checked_files={**pins,CP['path']:CP['sha256']},compiler_launch_authorized=False,actual_boundary_review_passed=True,blocking_findings=[],final_root_absence=cap['final_absence'],proof_acceptance=False,full_port_complete=False)
 return cap,report
seen=[];leaf_size=1
def fictional_inspector(path,d):seen.append(str(path));return {'identity':{'size':leaf_size}}
w['inspect_leaf']=fictional_inspector
for count in [0,1,8190,8191,8192,12274,16381,16382,16383,16384,16385]:
 cap,report=fixture(count)
 if 1<=count<=16382:
  full=w['derive_final_map'](cap,CP,report,RP,[cap['source']]);check('two-slot composition '+str(count),len(full)==count+2 and full[CP['path']]==CP['sha256'] and full[RP['path']]==RP['sha256'])
 else:rejected('reserved capsule boundary '+str(count),lambda:w['derive_final_map'](cap,CP,report,RP,[]))
 before=len(seen)
 if 1<=count<=16384:
  inventory,total=w['preflight'](cap['input_refs']);check('final map count '+str(count),len(inventory)==total==count and len(seen)-before==count)
 else:rejected('final count refusal '+str(count),lambda:w['preflight'](cap['input_refs']));check('count refuses before inspector '+str(count),len(seen)==before)
for invalid in [None,True,[],{'relative':D},{str(R/'fictional-writer-v4/.env'):D},{str(R/'fictional-writer-v4/0'):'A'*64}]:rejected('invalid final map '+repr(invalid),lambda:w['preflight'](invalid))
leaf_size=w['MAX_TOTAL'];cap,report=fixture(1);check('total byte cap inclusive',w['preflight'](cap['input_refs'])[1]==w['MAX_TOTAL']);leaf_size=w['MAX_TOTAL']+1;rejected('total byte cap plus one',lambda:w['preflight'](cap['input_refs']));leaf_size=1
cap,report=fixture(3)
for k in ['source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence']:
 bad=copy.deepcopy(cap);bad[k]['sha256']='f'*64;rejected('missing exact capsule anchor '+k,lambda:w['derive_final_map'](bad,CP,report,RP,[]))
rejected('required source pin missing',lambda:w['derive_final_map'](cap,CP,report,RP,[w['ref'](R/'fictional-writer-v4/missing',D)]))
for path in [CP['path'],RP['path']]:
 bad=copy.deepcopy(cap);bad['input_refs'][path]=D;rejected('capsule/report cycle '+path,lambda:w['derive_final_map'](bad,CP,report,RP,[]))
for k,v in [('checked_files',cap['input_refs']),('final_root_absence',w['ref'](R/'fictional-writer-v4/different',D)),('actual_boundary_review_passed',1),('compiler_launch_authorized',0),('proof_acceptance',True),('blocking_findings',['x'])]:
 bad=copy.deepcopy(report);bad[k]=v;rejected('report refusal '+k,lambda:w['derive_final_map'](cap,CP,bad,RP,[]))
for k,v in [('schema','replay'),('issuer','peer'),('all_relevant_controls_listed',1),('proof_acceptance',0),('full_port_complete',True)]:
 bad=copy.deepcopy(cap);bad[k]=v;rejected('capsule refusal '+k,lambda:w['derive_final_map'](bad,CP,report,RP,[]))
main_node=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main');exclusion=next(n for n in ast.walk(main_node)if isinstance(n,ast.For) and isinstance(n.target,ast.Name) and n.target.id=='p' and isinstance(n.iter,ast.Tuple) and any(isinstance(x,ast.Name)and x.id=='REQUEST' for x in n.iter.elts))
code=compile(ast.Module(body=[exclusion],type_ignores=[]),'<exact future-output exclusion>','exec');w['pins']={};exec(code,w);checks.append('exact future exclusion permits no outputs')
for path in [w['REQUEST'],w['GATE'],w['BOUNDARY_ACCEPTANCE'],w['ATTEMPT']/'issuance.json']:
 w['pins']={str(path):D};rejected('future output excluded '+str(path),lambda:exec(code,w))
request=copy.deepcopy(rt);request.update(issued_utc='2026-12-11T01:00:01+00:00',one_shot=True,serial_slot_assigned=True,no_intervening_command_jobs=True,late_gate_utc_after_capture_authorized=True)
for k,pth in [('root_source_review',w['ROOT_REVIEW']),('capsule',w['CAPSULE']),('independent_boundary_review',w['REPORT']),('preparation_root_acceptance',w['PREPARATION_ACCEPTANCE']),('boundary_root_acceptance',w['BOUNDARY_ACCEPTANCE'])]:request[k]=w['ref'](pth,D)
w['validate_request'](request,checked[str(H/'materialize.py')]);checks.append('exact future request schema pure positive')
for k in ['one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized']:
 bad=copy.deepcopy(request);bad[k]=1;rejected('request bool primitive '+k,lambda:w['validate_request'](bad,checked[str(H/'materialize.py')]))
for k in ['root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance']:
 bad=copy.deepcopy(request);bad[k]['path']=str(R/'fictional-writer-v4/old-generation');rejected('request replay '+k,lambda:w['validate_request'](bad,checked[str(H/'materialize.py')]))
source_review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':{str(w['SELF']):D}};w['source_review'](source_review,{str(w['SELF']):D},'fictional');checks.append('source review exact pure positive')
for k,v in [('issuer','peer'),('source_review_passed',1),('proof_acceptance',0),('checked_files',{})]:
 bad=copy.deepcopy(source_review);bad[k]=v;rejected('source review refusal '+k,lambda:w['source_review'](bad,{str(w['SELF']):D},'fictional'))
prepared={'history_ref':w['ref'](w['HISTORY'],D)};prep={k:None for k in w['PREPARATION_ACCEPTANCE_FIELDS'].split()};prep.update(schema=contract['future_record_schema'],issuer='root',actual_tool_terminal_exit_code=0,actual_tool_session=None,preparation_result=cap['original_preparation'],history=prepared['history_ref'],tool_terminal_collection=cap['preparation_collection'])
for k in contract['required_true_fields']:prep[k]=True
for k in contract['required_false_fields']:prep[k]=False
prep['checked_files']={v['path']:v['sha256'] for v in [prep['preparation_result'],prep['history'],prep['tool_terminal_collection']]}
boundary={k:None for k in w['BOUNDARY_ACCEPTANCE_FIELDS'].split()};boundary.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',capsule=request['capsule'],independent_boundary_review=request['independent_boundary_review'],tool_terminal_collection=w['ref'](w['BOUNDARY_COLLECTION'],D),actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True,proof_acceptance=False,full_port_complete=False)
for session in [None,42]:prep['actual_tool_session']=session;w['validate_attestations'](request,cap,prepared,prep,boundary);checks.append('attestation positive session '+str(session))
for k,values in [('actual_tool_terminal_exit_code',[True,0.0,-1]),('actual_tool_session',[True,42.0,0,-1])]:
 for v in values:
  bad=copy.deepcopy(prep);bad[k]=v;rejected('typed attestation '+k+repr(v),lambda:w['validate_attestations'](request,cap,prepared,bad,boundary))
for k in contract['required_true_fields']+contract['required_false_fields']:
 bad=copy.deepcopy(prep);bad[k]=1 if prep[k]is True else 0;rejected('primitive attestation flag '+k,lambda:w['validate_attestations'](request,cap,prepared,bad,boundary))
bad=copy.deepcopy(prep);bad['checked_files']={};rejected('attestation evidence omission',lambda:w['validate_attestations'](request,cap,prepared,bad,boundary))
for raw in [b'{"a":1,"a":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:rejected('strict JSON refusal '+raw.decode(),lambda:w['strict_json'](raw))
check('strict JSON genuine zero',w['strict_json'](b'{"x":0}')=={'x':0})
w['request_chronology'](request,[{'recorded_utc':'2026-12-11T01:00:00+00:00'}],'2026-12-11T01:00:02+00:00');checks.append('request chronology pure positive')
rejected('request precedes provenance',lambda:w['request_chronology'](request,[{'recorded_utc':'2026-12-11T01:00:03+00:00'}],'2026-12-11T01:00:02+00:00'))
rejected('request after writer start',lambda:w['request_chronology'](request,[{'recorded_utc':'2026-12-11T01:00:00+00:00'}],'2026-12-11T01:00:00+00:00'))
# A selected pure comparison checks unchanged history and typed old fields.
original={k:None for k in w['PREPARATION_FIELDS'].split()};history={'fictional':True};raw=w['encode'](history);original.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=w['ref'](w['HISTORY'],w['digest'](raw)),complete_input_refs={})
for k in ['physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:original[k]=False
current=copy.deepcopy(original);current['complete_input_refs']={'fictional':'a'};buffers={str(w['HISTORY']):raw};w['compare_prepared'](current,original,current['complete_input_refs'],buffers);checks.append('expanded preparation preserves history')
for k,v in [('history',{'fictional':1}),('proof_acceptance',0),('leaders',[])]:
 bad=copy.deepcopy(current);bad[k]=v;rejected('preparation typed equality '+k,lambda:w['compare_prepared'](bad,original,current['complete_input_refs'],buffers))
rejected('history exact raw bytes',lambda:w['compare_prepared'](current,original,current['complete_input_refs'],{str(w['HISTORY']):raw+b' '}))
read(__file__)
result={'schema':'promotion_gate_writer_v4_independent_source_checks_v1','check_count':len(checks),'checks':checks,'checked_files':checked,'author_manifest_file_count':38,'changed_assignments':sorted(changed),'changed_function_only':'preflight error-label literal','unchanged_definitions':31,'count_cap':16384,'capsule_reserved_slots':2,'max_capsule_input_count':16382,'source_review_passed':True,'blocking_findings':[],'scope':'Bounded source/JSON metadata authentication and exact AST-selected pure predicates with owned fictional input maps. Physical inspect_leaf is replaced only in preflight by an in-memory size stub. No runtime metadata maps followed, physical reader, loader, main, capture, preparation, materialization, scan, compiler, guard or gate called. Author62+55 checks are bound, not rerun.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'status':'passed','check_count':len(checks),'checked_files':len(checked),'result_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
