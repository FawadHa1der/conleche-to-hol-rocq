"""Independent source/retained-JSON review. No native payload or operational calls."""
import argparse,ast,collections,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-source-v1';RH=E/'persistent-string-promotion-generation7-preservation-root-source-v1';OLD=E/'persistent-string-promotion-generation6-preservation-source-v1';OR=E/'persistent-string-promotion-generation6-preservation-root-source-v1';HERE=E/'persistent-string-promotion-generation7-preservation-independent-source-v1'
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7');OUTER=E/'persistent-string-promotion-actual-launch-v7'
checked={};buffers={};checks=[]
def check(name,value):assert value,name;checks.append(name)
def raw(path,pin):
    path=Path(path);assert path.is_relative_to(C),'no native/input-map dereference'
    data=path.read_bytes();assert len(data)<=32*2**20
    check('exact finite source or retained metadata '+str(path),hashlib.sha256(data).hexdigest()==pin);checked[str(path)]=pin;buffers[str(path)]=data;return data
def docref(row):return json.loads(raw(row['path'],row['sha256']))
def doc(path):return json.loads(buffers[str(path)])
def save(path,value):
    data=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(data)
    return {'path':str(path),'sha256':hashlib.sha256(data).hexdigest()}
parser=argparse.ArgumentParser();parser.add_argument('--configuration-path',required=True);parser.add_argument('--configuration-sha256',required=True);args=parser.parse_args()
config=docref({'path':args.configuration_path,'sha256':args.configuration_sha256})
manifest=docref(config['manifest']);freeze=docref(config['freeze'])
mpins=manifest['checked_source_and_retained_metadata'];check('finite exact source metadata members',len(mpins)==manifest['file_count'] and 0<len(mpins)<512)
total=0
for p,d in mpins.items():
    data=raw(p,d);check('exact finite member size '+p,len(data)==manifest['file_sizes'][p]);total+=len(data)
check('exact finite source metadata total bytes',total==manifest['total_bytes'])
check('payload declarations never dereferenced',manifest['runtime_payload_maps_dereferenced']is False and manifest['worker_or_launcher_executed']is False)
known={'worker.py':config['worker']['sha256'],'launch-recipe.json':config['recipe']['sha256']}
for name,pin in known.items():check('exact concrete candidate '+name,checked[str(H/name)]==pin)
check('exact root launcher candidate',checked[str(RH/'launch.py')]==config['launcher']['sha256'])
check('exact root command template',checked[str(RH/'command-template.json')]==config['template']['sha256'])
params=doc(H/'PARAMETERS.resolved.json');recipe=doc(H/'launch-recipe.json');controls=doc(H/'complete-control-pins.json');pins=controls['checked_files_declared_only'];history=docref(params['complete_history']);root=docref(params['root_failure_disposition']);peer=docref(params['failure_peer_results'])
check('root failure metadata exactd73d',params['root_failure_disposition']['sha256']=='e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834')
check('exact compact history and source-only pending union',params['complete_history']==config['history']and history['complete_control_union_accepted']is False and history['root_control_union_acceptance_required']is True)
check('root failure record still grants no archive/live authority',root['complete_control_union_accepted']is False and root['whole_failed_generation_archived']is False and root['kernel_audit_performed']is False)
def retained(original):
    row=root['retained_copies'][str(original)];check('retained original metadata identity '+str(original),root['checked_files'][str(original)]==row['sha256']);return docref(row)
result=retained(B/'partial-extension-result.json');receipt_meta=docref(params['declared_command_metadata']);markers=docref(params['marker_metadata']);census=docref(params['generation_census']);prior=docref(params['prior_history'])
check('exact failure result and118 commands',params['failed_result_declared']['sha256']=='d92fe342c826721785a5fa635a53e3ad0efa8615646eb7c98396cb0de7ece100'and result['status']=='not_passed'and len(result['commands'])==118)
declared={};inputs={};receipts={};evidence={};leaders=[];parsed=[]
def add(target,p,d):assert p not in target or target[p]==d;target[p]=d
for item,row in zip(result['commands'],receipt_meta['rows']):
    value=retained(item['receipt']);parsed.append(value);leaders.append(value['leader']);add(receipts,item['receipt'],item['receipt_sha256'])
    check('receipt sequence '+item['label'],row['receipt']=={'path':item['receipt'],'sha256':item['receipt_sha256']}and row['label']==item['label'])
    check('receipt parsed inputs/leader/status '+item['label'],row['inputs']==value['inputs']and row['leader']==value['leader']and row['status']==value['status']and row['exit_code']==value['exit_code'])
    for p,d in value['inputs'].items():add(inputs,p,d)
    local={str(Path(item['receipt']).parent/n):d for n,d in value['evidence_files'].items()}
    check('complete raw declarations '+item['label'],local==row['evidence_files'])
    for p,d in local.items():add(evidence,p,d)
check('956inputs118receipts589raw declarations',len(inputs)==956 and len(receipts)==118 and len(evidence)==589 and inputs==receipt_meta['declared_input_refs']and evidence==receipt_meta['declared_raw_evidence_refs'])
check('117 command passes plus one syntax failure',collections.Counter(v['status']for v in parsed)=={'command_passed_not_proof_accepted':117,'command_failed':1})
failed=parsed[-1];check('exact compiler syntax failure and absent stop action',failed['status']=='command_failed'and type(failed['exit_code'])is int and failed['exit_code']==1 and failed['failure']=='RuntimeError: nonzero command exit'and failed['elapsed_seconds']==0.6428923299972666 and 'stop_action'not in failed and root['stop_action']is None and peer['stop_action']==[])
check('exact failed receipt2d85',result['commands'][-1]['receipt_sha256']==params['failed_receipt_declared']['sha256']=='2d85ff82b6ecfe8543b27228fd4d639e0b4129975419a740cca6221ce8d1088d')
check('failed policy/log retained',failed['policy']['timeout_seconds']==300 and failed['policy']['rss_cap_bytes']==4*2**30 and failed['policy']['reserve_bytes']==7*2**30 and failed['evidence_files']['command.log']=='80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980')
check('692 marker577copy declaration boundary',markers['marker_count']==len(markers['markers'])==692 and markers['copy_count']==len(markers['copies'])==577 and markers['kind_counts']=={'compiled':115,'reused_partial_certificate':577})
marker_map={}
for name,row in markers['markers'].items():
    check('marker declaration '+name,row['original_path']==str(B/'compiled'/(name+'.json'))and row['record']['module']==name and row['record']['kind']==row['kind']);add(marker_map,row['original_path'],row['sha256'])
for name,row in markers['copies'].items():
    check('copied-origin metadata '+name,row['original_path']==str(B/'copies'/(name+'.json'))and row['record']['module']==name);add(marker_map,row['original_path'],row['sha256'])
check('complete1269 marker/copy declarations',len(marker_map)==1269 and marker_map==markers['checked_files'])
check('stat census metadata only',census['content_hashing_performed']is False and census['file_count']==12441 and census['directory_count_including_root']==721 and census['total_file_bytes']==97433822)
check('stat census independently summed',sum(r['kind']=='file'for r in census['rows'])==12441 and sum(r['kind']=='directory'for r in census['rows'])==721 and sum(r['size_bytes']for r in census['rows']if r['kind']=='file')==97433822)
check('exact accepted prior a7e86 history',params['prior_history']==history['prior_history']and params['prior_history']['sha256']=='a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab')
check('all11 old jobs unchanged and one actual failure appended',history['jobs'][:11]==prior['jobs']and len(history['jobs'])==12 and history['jobs'][-1]['session_id']==48634 and history['jobs'][-1]['actual_command_count']==118 and history['jobs'][-1]['preservation']is None)
check('genuine null session retained without invented archive job',sum(j['session_id']is None for j in history['jobs'])==1 and history['preserved_null_session_job_index']==3 and history['ordinary_jobs_added_for_metadata']is False)
check('703 complete leaders preserve prior585 plus118',len(history['prior_leaders'])==585 and history['new_leaders']==leaders and history['leaders']==history['prior_leaders']+leaders and len(history['leaders'])==703)
check('64 control union retains59 prior plus exact5 new',history['prior_controls']==prior['all_known_control_pids']and len(history['prior_controls'])==59 and history['new_controls']==[166343,166345,166346,166347,166363]and history['required_absent_pids']==sorted(set(history['prior_controls'])|set(history['new_controls']))and len(history['required_absent_pids'])==64)
check('retained service599 raw row and metadata cutoff',history['excluded_persistent_executor']['recorded_row']==history['recorded_launcher_ancestry'][-1]and history['excluded_persistent_executor']['pid']==599 and history['excluded_persistent_executor']['recorded_row']['start_ticks']==1908 and 599 not in history['required_absent_pids'])
check('exact raw ancestry chain and receipt parent evidence',[(r['pid'],r['ppid'])for r in history['recorded_launcher_ancestry']]==[(166347,166346),(166346,166345),(166345,166343),(166343,599),(599,0)]and {r['ppid']for r in leaders}=={166363})
for row in params['additional_control_refs']:raw(row['path'],row['sha256']);add(declared,row['path'],row['sha256'])
for p,d in root['checked_files'].items():add(declared,p,d)
check('148 retained copy descriptors supported',len(root['retained_copies'])==148)
for original,row in root['retained_copies'].items():
    check('retained copy declaration '+original,root['checked_files'][original]==row['sha256']);add(declared,original,row['sha256']);add(declared,row['path'],row['sha256'])
for field in ['root_failure_disposition','failure_peer_results','complete_history','actual_failed_guard_collection','guard_command_template','prior_history']:
    row=params[field];add(declared,row['path'],row['sha256'])
for field in ['marker_copy_metadata','receipt_metadata','generation_stat_census','history_control_metadata']:
    row=peer[field];add(declared,row['path'],row['sha256'])
for rows in [inputs,receipts,evidence,marker_map]:
    for p,d in rows.items():add(declared,p,d)
outcome=retained(OUTER/'outer-outcome.json');add(declared,outcome['root_gate_path'],outcome['root_gate_sha256'])
sourceplan=doc(C/'persistent-string-promotion-launcher-candidate-v12.json');sourcepins=doc(C/'persistent-string-promotion-linux-source-pins-v7.json')
for path in [C/'persistent-string-promotion-launcher-candidate-v12.json',C/'persistent-string-promotion-linux-source-pins-v7.json',E/'launch-persistent-string-promotion-actual-v9.py']:add(declared,str(path),checked[str(path)])
for row in sourceplan['static_provenance'].values():add(declared,row['path'],row['sha256'])
for name,pin in [('AguaLArenaPoolCopy0','809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'),('AguaLArenaNameStringPromotionPreparation','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'),('AguaLArenaPoolCopy0Loop','9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')]:
    check('failed current/staged declared source '+name,sourcepins[name]==inputs[str(B/(name+'.v'))]==pin);add(declared,str(R/'rocq'/(name+'.v')),pin);add(declared,str(B/(name+'.v')),pin)
oldrecipe=doc(OLD/'launch-recipe.json')
for key in ['python','runner']:add(declared,oldrecipe[key]['path'],oldrecipe[key]['sha256'])
check('independently reconstructed complete worker declaration union',declared==pins and len(pins)==config['worker_pin_count'])
old=buffers[str(OLD/'worker.py')].decode();new=buffers[str(H/'worker.py')].decode();ot=ast.parse(old);nt=ast.parse(new)
defs=lambda tree,text:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n))for n in tree.body if isinstance(n,ast.FunctionDef)}
od=defs(ot,old);nd=defs(nt,new);check('same16 worker functions',od.keys()==nd.keys()and len(od)==16)
for name in od:
    if name!='main':check('unchanged worker helper '+name,od[name]==nd[name])
def assignment(node):return node.targets[0].id if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)else None
values={assignment(n):n.value for n in nt.body if assignment(n)}
pinvalue=values['PINS'];extracted=ast.literal_eval(pinvalue.generators[0].iter.func.value);check('worker literal PINS equals exact declared map',extracted==declared)
changed={'BUILD','OUTER','DEST','FAILED','COLLECTION','TEMPLATE','HISTORY','PINS','SOURCE'}
rest=lambda t:[ast.dump(n,include_attributes=False)for n in t.body if assignment(n)not in changed and not(isinstance(n,ast.FunctionDef)and n.name=='main')]
check('other worker module AST unchanged',rest(ot)==rest(nt))
expectedpaths={'BUILD':str(B),'OUTER':str(OUTER),'DEST':str(E/'persistent-string-promotion-failure-v7'),'FAILED':params['failed_receipt_declared']['path'],'COLLECTION':params['actual_failed_guard_collection']['path'],'TEMPLATE':params['guard_command_template']['path'],'HISTORY':params['complete_history']['path'],'SOURCE':str(R/'rocq/AguaLArenaNameStringPromotionPreparation.v')}
for name,path in expectedpaths.items():check('exact worker path '+name,isinstance(values[name],ast.Call)and isinstance(values[name].func,ast.Name)and values[name].func.id=='Path'and ast.literal_eval(values[name].args[0])==path)
newchunks=['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']
# Reproduction uses the pure author renderer only after independent receipt/history/pin reconstruction.
derive_bytes=raw(params['derive_source']['path'],params['derive_source']['sha256']);derive_scope={'__name__':'peer_pure_source_renderer'}
exec(compile(derive_bytes,params['derive_source']['path'],'exec',dont_inherit=True,optimize=0),derive_scope)
expected,_,_=derive_scope['derive_worker'](old,declared,params['complete_history']['path'],history,{'file_count':12441,'directory_count_including_root':721,'regular_file_bytes':97433822},failed,params['failed_receipt_declared']['path'],118,markers['kind_counts'],params['failure_summary'])
check('full worker source reproduction from independently reconstructed retained inputs',new==expected)
begin,end='    need(not DEST.exists()',"    report = {'schema':"
check('archive/readback/inventory block exactly inherited',old[old.index(begin):old.index(end)]==new[new.index(begin):new.index(end)])
check('final inventory/archive hash check retained',"need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"in new)
check('exact absent stop action source clause',"'stop_action' not in receipt"in nd['main'][1]and "receipt['stop_action']"not in nd['main'][1])
failure_predicates=[x.args[0]for x in ast.walk(nt)if isinstance(x,ast.Call)and isinstance(x.func,ast.Name)and x.func.id=='need'and x.args and "'stop_action' not in receipt"in ast.unparse(x.args[0])]
check('one exact failure absence predicate',len(failure_predicates)==1)
def evaluate_failure(record):
    failed_path=Path(params['failed_receipt_declared']['path'])
    def pinned_log(path):assert path==failed_path.parent/'command.log';return '80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980'
    return eval(compile(ast.Expression(failure_predicates[0]),'<pure exact failure predicate>','eval'),{'receipt':record,'FAILED':failed_path,'sha':pinned_log})
check('actual failed receipt satisfies exact predicate',evaluate_failure(failed)is True)
for unexpected in (None,[],[{'signal':15}]):
    sample=copy.deepcopy(failed);sample['stop_action']=unexpected
    check('present stop_action refused '+repr(unexpected),evaluate_failure(sample)is False)

oldroot=buffers[str(OR/'launch.py')].decode();newroot=buffers[str(RH/'launch.py')].decode()
expected=oldroot.replace('generation6','generation7').replace('persistent-string-promotion-failure-v6','persistent-string-promotion-failure-v7').replace("len(history['leaders'])==582 and len(history['required_absent_pids'])==47","len(history['leaders'])==703 and len(history['required_absent_pids'])==64").replace('complete582/47 history','complete703/64 history')
check('independent exact full launcher reconstruction',newroot==expected)
rd=defs(ast.parse(oldroot),oldroot);rn=defs(ast.parse(newroot),newroot)
for name in rd:
    if name!='main':check('unchanged root launcher helper '+name,rd[name]==rn[name])
conservation=docref(config['conservation_peer'])
check('separate independent main/AST conservation peer passed',conservation['source_conservation_review_passed']is True and conservation['blocking_findings']==[])
for p,d in conservation['checked_files'].items():raw(p,d)
check('conservation peer binds these exact concrete files',conservation['checked_files'].get(str(H/'worker.py'))==known['worker.py']and conservation['checked_files'].get(str(RH/'launch.py'))==checked[str(RH/'launch.py')])
policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
check('exact unchanged archive profile/shared lock',recipe['policy']==oldrecipe['policy']==policy)
loader=buffers[str(H/'exact-source-dispatch-guard.py.txt')];check('exact unchanged loader3a8495',hashlib.sha256(loader).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
check('exact seven worker args',recipe['worker_command_argv']==[oldrecipe['python']['path'],'-I','-B','-c',loader.decode(),str(H/'worker.py'),known['worker.py']])
expectedinputs={**declared,str(H/'worker.py'):known['worker.py'],str(H/'exact-source-dispatch-guard.py.txt'):hashlib.sha256(loader).hexdigest()};check('exact complete runner input union',recipe['exact_input_sha256']==expectedinputs and len(expectedinputs)==config['runner_input_count'])
args=oldrecipe['runner_command_argv'][:oldrecipe['runner_command_argv'].index('--input')];args[args.index('--evidence')+1]='/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1'
for path in sorted(expectedinputs):args.extend(['--input',path])
outputs=[str(E/'persistent-string-promotion-failure-v7'/name)for name in ['inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json']]
for path in outputs:args.extend(['--output',path])
args.extend(['--',*recipe['worker_command_argv']]);check('exact runner args all inputs/four outputs/caps',recipe['runner_command_argv']==args and recipe['expected_output_paths']==outputs)
roottemplate=doc(RH/'command-template.json');oldtemplate=doc(OR/'command-template.json');normalized=copy.deepcopy(roottemplate);normalized['argv'][5:]=oldtemplate['argv'][5:]
for key in ['schema','actual_tool_collection_schema','outer_outcome_schema']:normalized[key]=oldtemplate[key]
check('only root source/review/generation template fields changed',normalized==oldtemplate)
check('root argv exact one null review digest',roottemplate['argv'][5:]==[str(RH/'launch.py'),checked[str(RH/'launch.py')],str(C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'),None])
check('fresh controls/resource prerequisites unchanged',recipe['future_root_admission']=={**oldrecipe['future_root_admission'],'all_required_control_pids':history['required_absent_pids'],'fresh_complete_leader_scan_count':703})
check('inert recipe all actual anchors null',all(recipe[k]is None for k in ['actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection','independent_source_review','root_source_review'])and all(recipe[k]is False for k in ['actual_job_started','compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete','ready']))
# Execute only pure terminal validator definitions against retained JSON; never main.
pure={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_failed_collection'};nodes=[n for n in nt.body if isinstance(n,ast.FunctionDef)and n.name in pure]
scope={'ROOT':R,'json':json,'math':math,'datetime':datetime,'shlex':shlex,'OUTCOME_ORDER':'schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split()}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure retained terminal validator>','exec'),scope)
collection=docref(params['actual_failed_guard_collection']);guard=docref(params['guard_command_template']);argv=list(guard['argv']);argv[-1]=outcome['root_gate_sha256']
scope['validate_failed_collection'](collection,argv,outcome);check('full exact retained48634 collection validates purely',collection['session_id']==48634 and [c['tool_result']['chunk_id']for c in [collection['start'],*collection['collections']]]==newchunks)
for label,mutate in [('wrong final exit',lambda v:v['tool_result'].__setitem__('exit_code',0)),('missing poll timestamp',lambda v:v['collections'][0].pop('recorded_utc')),('changed stdout',lambda v:v['start']['tool_result'].__setitem__('output','altered')),('wrong session',lambda v:v.__setitem__('session_id',73700))]:
    sample=copy.deepcopy(collection);mutate(sample)
    try:scope['validate_failed_collection'](sample,argv,outcome)
    except (ValueError,AssertionError,KeyError,TypeError):check('pure terminal refusal '+label,True)
    else:raise AssertionError(label+' unexpectedly accepted')
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
review={'schema':'persistent_string_promotion_generation7_preservation_independent_source_review_v1','scope':'Independent frozen worker/root-launcher source and finite retained JSON metadata review. Native payload/declared input maps not dereferenced; source/metadata archive or process operations not performed.','source_review_passed':True,'blocking_findings':[],'worker':recipe['worker'],'recipe':{'path':str(H/'launch-recipe.json'),'sha256':known['launch-recipe.json']},'root_launcher':{'path':str(RH/'launch.py'),'sha256':checked[str(RH/'launch.py')]},'source_manifest':{'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]},'source_freeze':{'path':str(H/'freeze.json'),'sha256':checked[str(H/'freeze.json')]},'checked_files':dict(sorted(checked.items())),'checks':checks,'checks_count':len(checks),'declared_worker_pins':len(pins),'declared_runner_inputs':len(expectedinputs),'source_only':True,'all15_worker_and7_launcher_non_main_functions_unchanged':True,'archive_integrity_block_byte_identical':True,'source_control_boundary':'Metadata excludes retained persistent599 row only; exact703/64 vector. Failure and history complete_control_union_accepted stay false. Later root source clearance must bind explicit cutoff approval; fresh current absence/resources/serial lock remain required.','pending_preservation_history_is_accepted_recovery_history':False,'native_payload_maps_dereferenced':False,'worker_launcher_inventory_scan_archive_or_proof_executed':False,'actual_preservation_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=save(HERE/'review.json',review);print(json.dumps({'review':ref,'checks':len(checks),'checked_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
