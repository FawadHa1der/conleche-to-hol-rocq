"""Finite source authentication and AST-selected pure fictional writer predicates only."""
import ast,copy,datetime,hashlib,json,math,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v3';B=E/'persistent-string-promotion-gate-materialization-source-v2';O=Path(__file__).parent
checks=[];checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);s=p.stat();b=p.read_bytes();t=p.stat();fields=('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')
 assert stat.S_ISREG(s.st_mode) and not p.is_symlink() and all(getattr(s,k)==getattr(t,k)for k in fields)
 d=digest(b);assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):
 assert v,n
 checks.append(n)
def reject(n,fn):
 try:fn()
 except (ValueError,TypeError,KeyError):checks.append(n)
 else:raise AssertionError(n+' unexpectedly accepted')
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assigns(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
manifest=doc(H/'manifest.json','1baaff44dea613c01c9e174fe8b8ab381c62f92cebaf177f1482825bdfe8d8b0')
for p,h in manifest['checked_files'].items():assert len(read(p,h))==manifest['file_sizes'][p]
check('all27 finite author pins and byte sizes verified',len(manifest['checked_files'])==manifest['file_count']==27)
freeze=doc(H/'freeze.json','ba74cdbb73b4fe40afd8add3d693a4ede9c8751b6e91c59cf0b58bb0bdf44434')
check('immutable author freeze remains source-only pending independent review',freeze['manifest']==ref(H/'manifest.json')and freeze['source']==ref(H/'materialize.py')and freeze['source_review_passed']is False and freeze['independent_source_review']is None and freeze['root_source_review']is None)
old=read(B/'materialize.py','952e2ccb6da2e62ec218c7ede3e1a439d05260996c68d94828cc438c1e05639e').decode()
new=read(H/'materialize.py','9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92').decode()
ot=ast.parse(old);nt=ast.parse(new);od=defs(old);nd=defs(new);oa=assigns(ot);na=assigns(nt)
check('all32 definitions unchanged without additions',len(od)==32 and od==nd)
for n in sorted(od):check('unchanged definition '+n,od[n]==nd[n])
changed={k for k in oa if ast.dump(oa[k])!=ast.dump(na[k])}
expected={'ATTEMPT','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION','CAPSULE','DEST','MATERIALIZER','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','MATERIALIZER_SHA','PREPARATION_ACCEPTANCE','REPORT','REQUEST','ROOT_REVIEW','SELF'}
check('exact14 changed globals',set(oa)==set(na)and changed==expected and set(freeze['changed_assignments'])==expected)
def stripped(t):return ast.Module(body=[n for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected)],type_ignores=[])
check('all other module AST unchanged',ast.dump(stripped(ot))==ast.dump(stripped(nt)))
params=doc(H/'source-parameters.resolved.json');template_params=doc(H/'source-parameters.template.json');generation=doc(H/'source-generation.json')
p=params['writer_parameters'];check('resolved parameter inventory is exactly14',set(p)==expected)
rendered=old
for k in sorted(expected):
 value=repr(p[k])if k.endswith('_SHA')else 'Path('+repr(p[k])+')';segment=ast.get_source_segment(old,oa[k]);assert rendered.count(segment)==1
 rendered=rendered.replace(segment,k+'='+value,1)
check('independently reconstructed source matches byte-for-byte',rendered==new)
only=copy.deepcopy(template_params);only['writer_parameters']['MATERIALIZER_REVIEW_SHA']=p['MATERIALIZER_REVIEW_SHA']
check('resolved parameters fill only the historical MAT review null',only==params and template_params['writer_parameters']['MATERIALIZER_REVIEW_SHA']is None)
check('all ten future hashes remain unresolved',len(params['future_actual_anchors'])==10 and all(v['sha256']is None for v in params['future_actual_anchors'].values()))
check('source generation binds exact baseline source and parameter values',generation['baseline']==ref(B/'materialize.py')and generation['source']==ref(H/'materialize.py')and generation['source_parameters']==p and generation['changed_functions']==[] and generation['all32_definitions_byte_identical']is True and generation['other_module_AST_identical']is True)
for path,h in generation['checked_source_files'].items():read(Path(path)if Path(path).is_absolute()else R/path,h)
check('source-generation relative parameter label resolves to exact fixed repository source metadata',generation['checked_source_files']['verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v3/source-parameters.resolved.json']==checked[str(H/'source-parameters.resolved.json')])
mat=Path(p['MATERIALIZER']);matroot=Path(p['MATERIALIZER_REVIEW']);root=doc(matroot,'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280')
peerpath=C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json';peer=doc(peerpath,'dfe21ca85cce9d57921eaa8466003616e75506857fa97621a960812df3fcbe07')
check('concrete MAT6 root peer source descriptor chain',root['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v6'and root['issuer']=='root'and root['independent_source_review']==ref(peerpath)and peer['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v6'and root['source']==peer['source']==ref(mat)and p['MATERIALIZER_SHA']==checked[str(mat)]and p['MATERIALIZER_REVIEW_SHA']==checked[str(matroot)])
check('both MAT6 reviews bind source without runtime authority',all(d['source_review_passed']is True and d['blocking_findings']==[]and d['checked_files'][str(mat)]==checked[str(mat)]and all(d[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))for d in (root,peer)))
basepeer=doc(C/'persistent-string-promotion-gate-materialization-independent-source-review-v2.json')
check('immutable V2 independent clearance binds conserved baseline',basepeer['source']==ref(B/'materialize.py')and basepeer['source_review_passed']is True and basepeer['blocking_findings']==[]and basepeer['full_port_complete']is False)
contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json','f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c')
prior_contract=doc(basepeer['selected_acceptance_contract']['path'],basepeer['selected_acceptance_contract']['sha256'])
historical_contract=doc(basepeer['historical_acceptance_contract']['path'],basepeer['historical_acceptance_contract']['sha256'])
contract_delta={k for k in contract if contract[k]!=prior_contract[k]}
check('selected V7 acceptance contract changes exactly four output paths',set(contract)==set(prior_contract)and contract_delta=={'future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'})
check('historical V5 embedded contract stays predecessor only',historical_contract['future_record_path']!=contract['future_record_path']and contract['actual_record_issued']is False and contract['actual_preparation_accepted_by_this_contract']is False)

# Compile only a closed list of pure predicates and static Path/string/integer assignments.
# Physical reader, writer main, loader, prepare/materialize, output and clock functions are absent.
pure={'need','exact','ref','digest','encode','envelope','utc_time','strict_json','descriptor','source_review','no_proof','map_ref','canonical_input','derive_final_map','validate_request','validate_attestations','request_chronology','compare_prepared'}
nodes=[n for n in nt.body if isinstance(n,ast.Assign)or(isinstance(n,ast.FunctionDef)and n.name in pure)]
check('only18 selected pure definitions loaded',len([n for n in nodes if isinstance(n,ast.FunctionDef)])==18 and all(not isinstance(n,ast.FunctionDef)or n.name not in {'main','read_leaf','preflight','load_materializer','write_bytes','save','journal','inspect_leaf','ancestors','check_identity'}for n in nodes))
w={'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'Path':Path}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<V3 pure source predicate selection>','exec'),w)
check('fixed physical caps and full identity fields conserved',(w['MAX_FILES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(8192,256*2**20,2*2**30)and w['IDENTITY_KEYS']==('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
check('current acceptance exact fields and intentionally different version paths',set(contract['exact_fields'])==set(w['PREPARATION_ACCEPTANCE_FIELDS'].split())and contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and contract['future_record_path']==str(w['PREPARATION_ACCEPTANCE'])and contract['history_path']==str(w['HISTORY'])and contract['preparation_result_path']==str(w['DEST']/'preparation-result.json')and contract['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json'))
for path in [w['SELF'],w['ATTEMPT'],w['REQUEST'],w['ROOT_REVIEW'],w['CAPSULE'],w['REPORT'],w['PREPARATION_ACCEPTANCE'],w['BOUNDARY_ACCEPTANCE'],w['BOUNDARY_COLLECTION'],w['DEST'],w['MATERIALIZER'],w['MATERIALIZER_REVIEW']]:check('resolved fixed path '+path.name,str(path)in p.values())
command=doc(H/'command-template.json');oldcommand=doc(B/'command-template.json');reqtemplate=doc(H/'root-request-template.json');oldreqtemplate=doc(B/'root-request-template.json');terminal=doc(H/'terminal-collection-contract.json');oldterminal=doc(B/'terminal-collection-contract.json');guard=doc(H/'guard-command-template.json')
check('closed9 writer argv exact unchanged loader and isolated interpreter',len(command['argv'])==9 and command['argv'][:5]==oldcommand['argv'][:5]and command['argv'][0:4]==[w['PYTHON'],'-I','-B','-c']and len(command['argv'][4].encode())==2394 and digest(command['argv'][4].encode())=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
check('exact duplicate writer SHA handoff and only future request SHA null',command['argv'][5:]==[str(H/'materialize.py'),checked[str(H/'materialize.py')],checked[str(H/'materialize.py')],None]and command['root_request_path']==str(w['REQUEST']))
loader=ast.parse(command['argv'][4]);argv_assign=[n for n in ast.walk(loader)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
check('loader hands source and request digests to unchanged main',len(argv_assign)==1 and ast.get_source_segment(command['argv'][4],argv_assign[0])=='sys.argv=[p,*sys.argv[3:]]'and "source_sha,request_sha=sys.argv[1:]"in nd['main']and "need(len(sys.argv)==3"in nd['main'])
expected_cmd=copy.deepcopy(oldcommand);expected_cmd['argv'][5:8]=command['argv'][5:8];expected_cmd['root_request_path']=str(w['REQUEST'])
check('all other writer command template fields unchanged',command==expected_cmd)
expected_req=copy.deepcopy(oldreqtemplate);expected_req['source']=ref(H/'materialize.py')
check('root request template changes only writer source',reqtemplate==expected_req)
check('request runtime descriptors remain null and assertions false',all(reqtemplate[k]is None for k in ('issued_utc','root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance'))and all(reqtemplate[k]is False for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized','proof_acceptance','full_port_complete')))
expected_terminal=copy.deepcopy(oldterminal);expected_terminal['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v6/tool-terminal-collection.json');expected_terminal['outcome_path']=str(w['ATTEMPT']/'outcome.json')
check('terminal only two output paths changed with mandatory poll timestamps',terminal==expected_terminal and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and terminal['all_start_poll_terminal_returns_required']is True and type(terminal['terminal_exit_code_required'])is int and terminal['terminal_exit_code_required']==0)
read(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b')
check('guard byte-identical V11 with exact V6 gate path and only one null',checked[str(H/'guard-command-template.json')]=='9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b'and len(guard['argv'])==9 and guard['argv'][:5]==command['argv'][:5]and guard['argv'][7]==str(w['GATE'])and [i for i,v in enumerate(guard['argv'])if v is None]==[8])

# Tiny entirely in-memory fixtures use explicit fictional digests, never runtime evidence.
fsha='a'*64
def fref(path):return {'path':str(path),'sha256':fsha}
req=copy.deepcopy(reqtemplate);req['issued_utc']='2026-12-11T00:01:00+00:00'
for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):req[k]=True
anchor_pairs=[('root_source_review','ROOT_REVIEW'),('capsule','CAPSULE'),('independent_boundary_review','REPORT'),('preparation_root_acceptance','PREPARATION_ACCEPTANCE'),('boundary_root_acceptance','BOUNDARY_ACCEPTANCE')]
for key,glob in anchor_pairs:req[key]=fref(w[glob])
w['validate_request'](req,checked[str(H/'materialize.py')]);check('fictional new request accepted',True)
for key,glob in anchor_pairs:
 bad=copy.deepcopy(req);bad[key]['path']=str(B/'old-route.json');reject('old request route rejected '+key,lambda bad=bad:w['validate_request'](bad,checked[str(H/'materialize.py')]))
for key in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):
 for wrong in (False,1):
  bad=copy.deepcopy(req);bad[key]=wrong;reject('request primitive true required '+key+' '+repr(wrong),lambda bad=bad:w['validate_request'](bad,checked[str(H/'materialize.py')]))
bad=copy.deepcopy(req);bad['source']['sha256']='b'*64;reject('request source SHA replay rejected',lambda:w['validate_request'](bad,checked[str(H/'materialize.py')]))
for key in ('proof_acceptance','full_port_complete'):
 for wrong in (True,0):
  bad=copy.deepcopy(req);bad[key]=wrong;reject('primitive false authority '+key+' '+repr(wrong),lambda bad=bad:w['no_proof'](bad))
for raw in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}'):
 reject('strict JSON rejects '+raw.decode(),lambda raw=raw:w['strict_json'](raw))
check('canonical encoding distinguishes boolean integer float',len({w['encode'](v)for v in (False,0,0.0)})==3)
for path in ('/workspace/../escape','/workspace/.env','/workspace/a//b','/workspace/a\\b'):
 reject('descriptor rejects noncanonical path '+path,lambda path=path:w['descriptor'](fref(path)))

history={'fixture':True};historyraw=w['encode'](history);href={'path':str(w['HISTORY']),'sha256':digest(historyraw)}
prep={k:None for k in w['PREPARATION_FIELDS'].split()};prep.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=href,complete_input_refs={str(O/'fixture.json'):fsha},leaders=[0],required_absent_pids=[],latest_history_utc='2026-12-11T00:00:00+00:00',post_disposition_sessions=[],archive_representation={})
for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):prep[k]=False
capsmall={'original_preparation':fref(w['DEST']/'preparation-result.json'),'preparation_collection':fref(contract['tool_terminal_collection_path'])}
pa={k:None for k in w['PREPARATION_ACCEPTANCE_FIELDS'].split()};pa.update(schema=contract['future_record_schema'],issuer='root',recorded_utc='2026-12-11T00:00:00+00:00',preparation_result=capsmall['original_preparation'],history=href,tool_terminal_collection=capsmall['preparation_collection'],actual_tool_session=None,actual_tool_terminal_exit_code=0,input_count=1,input_bytes_per_pass=1,complete_input_count_with_history=2)
for k in contract['required_true_fields']:pa[k]=True
for k in contract['required_false_fields']:pa[k]=False
pa['checked_files']={v['path']:v['sha256']for v in (pa['preparation_result'],pa['history'],pa['tool_terminal_collection'])}
ba={k:None for k in w['BOUNDARY_ACCEPTANCE_FIELDS'].split()};ba.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',recorded_utc='2026-12-11T00:00:00+00:00',capsule=req['capsule'],independent_boundary_review=req['independent_boundary_review'],tool_terminal_collection=fref(w['BOUNDARY_COLLECTION']),actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True,proof_acceptance=False,full_port_complete=False)
for session in (None,7):
 good=copy.deepcopy(pa);good['actual_tool_session']=session;w['validate_attestations'](req,capsmall,prep,good,ba);check('fictional preparation session accepted '+str(session),True)
for wrong in (False,True,0.0,1,-15):
 bad=copy.deepcopy(pa);bad['actual_tool_terminal_exit_code']=wrong;reject('typed preparation exit rejects '+repr(wrong),lambda bad=bad:w['validate_attestations'](req,capsmall,prep,bad,ba))
for wrong in (False,True,7.0,0,-1,'7'):
 bad=copy.deepcopy(pa);bad['actual_tool_session']=wrong;reject('typed preparation session rejects '+repr(wrong),lambda bad=bad:w['validate_attestations'](req,capsmall,prep,bad,ba))
for key in contract['required_true_fields']:
 bad=copy.deepcopy(pa);bad[key]=1;reject('preparation true attestation rejects integer '+key,lambda bad=bad:w['validate_attestations'](req,capsmall,prep,bad,ba))
for key in contract['required_false_fields']:
 bad=copy.deepcopy(pa);bad[key]=0;reject('preparation false scope rejects integer '+key,lambda bad=bad:w['validate_attestations'](req,capsmall,prep,bad,ba))
bad=copy.deepcopy(pa);bad['history']['sha256']='b'*64;reject('preparation history descriptor mismatch',lambda:w['validate_attestations'](req,capsmall,prep,bad,ba))
bad=copy.deepcopy(ba);bad['tool_terminal_collection']['path']=str(B/'old-terminal.json');reject('boundary old terminal route rejected',lambda:w['validate_attestations'](req,capsmall,prep,pa,bad))
bad=copy.deepcopy(ba);bad['actual_boundary_terminal_accepted']=1;reject('boundary accepted flag requires primitive true',lambda:w['validate_attestations'](req,capsmall,prep,pa,bad))

# Extract only the two unchanged main assertions for primitive input counts/bytes.
mainnode=next(n for n in nt.body if isinstance(n,ast.FunctionDef)and n.name=='main')
labels={'root preparation declared counts','root preparation original byte census'};assertions=[]
for n in ast.walk(mainnode):
 if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='need'and len(n.value.args)==2 and isinstance(n.value.args[1],ast.Constant)and n.value.args[1].value in labels:assertions.append(n)
check('exact two typed census assertions selected without main',len(assertions)==2)
census=compile(ast.Module(body=assertions,type_ignores=[]),'<two unchanged main census assertions>','exec')
def census_test(value):
 ns=dict(w);ns.update(prep_acceptance=value,binding={'input_refs':{str(O/'fixture.json'):fsha}},original={'complete_input_refs':{'one':fsha,'history':href['sha256']}},buffers={str(O/'fixture.json'):b'x'});exec(census,ns)
census_test(pa);check('fictional typed census accepted',True)
for key in ('input_count','complete_input_count_with_history','input_bytes_per_pass'):
 for wrong in (True,1.0,-1):
  bad=copy.deepcopy(pa);bad[key]=wrong;reject('typed census rejects '+key+' '+repr(wrong),lambda bad=bad:census_test(bad))
expanded={**prep['complete_input_refs'],str(w['HISTORY']):href['sha256']};prepared=copy.deepcopy(prep);prepared['complete_input_refs']=expanded;buffers={str(w['HISTORY']):historyraw}
w['compare_prepared'](prepared,prep,expanded,buffers);check('pure expanded preparation preserves exact history',True)
bad=copy.deepcopy(prepared);bad['leaders']=[False];reject('typed preparation rejects boolean integer equivalence',lambda:w['compare_prepared'](bad,prep,expanded,buffers))
bad=copy.deepcopy(prepared);bad['proof_acceptance']=0;reject('prepared false scope requires primitive false',lambda:w['compare_prepared'](bad,prep,expanded,buffers))
badbuf={str(w['HISTORY']):historyraw+b' '};reject('existing history byte changes rejected',lambda:w['compare_prepared'](prepared,prep,expanded,badbuf))
bad=copy.deepcopy(prepared);bad['complete_input_refs']={};reject('expanded map omission rejected',lambda:w['compare_prepared'](bad,prep,expanded,buffers))
records=[{'recorded_utc':'2026-12-11T00:00:00+00:00'}];w['request_chronology'](req,records,'2026-12-11T00:02:00+00:00');check('ordered fictional request chronology accepted',True)
reject('request predating bound evidence rejected',lambda:w['request_chronology'](req,[{'recorded_utc':'2026-12-11T00:03:00+00:00'}],'2026-12-11T00:04:00+00:00'))
reject('request after writer start rejected',lambda:w['request_chronology'](req,records,'2026-12-11T00:00:30+00:00'))

cap={k:None for k in w['CAPSULE_FIELDS'].split()};cap.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',recorded_utc='2026-12-11T00:00:00+00:00',all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False)
capkeys=('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence')
for k in capkeys:cap[k]=fref(O/'fictional'/str(k+'.json'))
cap['input_refs']={cap[k]['path']:fsha for k in capkeys};required=[cap['source']]
report={k:None for k in w['BOUNDARY_FIELDS'].split()};report.update(schema='fictional source fixture',reviewer='fixture_peer',compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False,actual_boundary_review_passed=True,blocking_findings=[],checked_files={**cap['input_refs'],str(w['CAPSULE']):fsha},final_root_absence=cap['final_absence'])
out=w['derive_final_map'](cap,fref(w['CAPSULE']),report,fref(w['REPORT']),required);check('closed fictional map adds exactly capsule and report',out=={**cap['input_refs'],str(w['CAPSULE']):fsha,str(w['REPORT']):fsha})
for k in capkeys:
 bad=copy.deepcopy(cap);del bad['input_refs'][bad[k]['path']];reject('missing closed input rejects '+k,lambda bad=bad:w['derive_final_map'](bad,fref(w['CAPSULE']),report,fref(w['REPORT']),required))
bad=copy.deepcopy(report);bad['checked_files'][str(O/'extra.json')]=fsha;reject('peer checked-map addition rejected',lambda:w['derive_final_map'](cap,fref(w['CAPSULE']),bad,fref(w['REPORT']),required))
bad=copy.deepcopy(report);bad['actual_boundary_review_passed']=1;reject('boundary passed primitive true required',lambda:w['derive_final_map'](cap,fref(w['CAPSULE']),bad,fref(w['REPORT']),required))
reject('capsule old-path replay rejected',lambda:w['derive_final_map'](cap,fref(B/'old-capsule.json'),report,fref(w['REPORT']),required))
bad=copy.deepcopy(cap);bad['input_refs'][str(w['CAPSULE'])]=fsha;reject('capsule self-cycle rejected',lambda:w['derive_final_map'](bad,fref(w['CAPSULE']),report,fref(w['REPORT']),required))

# Authenticate retained author returns; no author suite or production entrypoint is rerun.
for filename,chunk,count,resultfile,countkey in [('candidate-test-tool-collection.json','a1f704',53,'candidate-test-results.json','checks'),('generator-test-tool-collection.json','511d55',59,'generator-test-results.json','check_count')]:
 raw=doc(H/filename);result=raw['tool_result'];output=json.loads(result['output']);reportdoc=doc(H/resultfile)
 check('retained exact source test return '+chunk,result['chunk_id']==chunk and type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result and output[countkey]==count and output['result_sha256']==checked[str(H/resultfile)]and reportdoc['check_count']==count and len(reportdoc['checks'])==count)
buildreturn=doc(H/'build-tool-collection.json');result=buildreturn['tool_result'];buildout=json.loads(result['output'])
check('retained source generation return binds candidate',result['chunk_id']=='857f16'and result['exit_code']==0 and 'session_id'not in result and buildout=={'source':ref(H/'materialize.py'),'actual_gate_issued':False,'full_port_complete':False})
freezereturn=doc(H/'freeze-tool-collection.json','6d058643ce85f66a7cabfc60e67d2b3978ad1253f989162d36a02bb874d8dd95');result=freezereturn['tool_result'];freezeout=json.loads(result['output'])
check('retained freeze return binds source manifest and freeze',result['chunk_id']=='f48f99'and result['exit_code']==0 and 'session_id'not in result and freezeout['manifest']==ref(H/'manifest.json')and freezeout['freeze']==ref(H/'freeze.json')and freezeout['source']==ref(H/'materialize.py')and freezeout['author_checks']==112)
for filename in ('candidate-test-tool-collection.json','generator-test-tool-collection.json','build-tool-collection.json','freeze-tool-collection.json'):
 record=doc(H/filename);check('complete source command retained '+filename,record['tool']=='exec_command'and record['arguments']['workdir']==str(R)and record['arguments']['cmd'].startswith(w['PYTHON']+' -I -B verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v3/')and record['arguments']['yield_time_ms']==1000)
read(O/'review-source.py');read(O/'review-attempt01-tool-return.json');read(__file__)
result={'schema':'promotion_gate_writer_v3_independent_source_checks_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks':checks,'checks_passed':len(checks),'checked_files':checked,'source_review_passed':True,'blocking_findings':[],'author_checks_bound_not_rerun':112,'source_definitions_byte_identical':32,'changed_assignments':sorted(changed),'pure_selected_functions':sorted(pure),'selected_main_assertions_only':sorted(labels),'scope':'Finite source/metadata hashing, exact14 assignment reconstruction, all32 definition conservation, concrete MAT root/peer bindings, exact templates and V7 acceptance routing, and tiny in-memory typed predicates selected by AST. No physical reader, writer main, load_materializer, prepare/materialize, output function or real process scan executes. No runtime checked maps are followed.','actual_payload_or_runtime_metadata_read':False,'actual_prepare_scan_materialize_or_gate_called':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
