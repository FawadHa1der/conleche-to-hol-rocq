"""Independent immutable actual binding/companion metadata conservation review.

Only the reviewed pure build_records runs, using already issued root parameters.
No timestamp/history issuance, production entrypoint, selected payload read/stat,
archive decoding, provider operation, proof or actual target write occurs here.
"""
import ast,copy,datetime,hashlib,json
from pathlib import Path
HERE=Path(__file__).parent
O=HERE.parent
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft';G=D/'binding-generation-v1'
RECEIPT='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json'
RECEIPT_SHA='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
checked={};checks=[];read_sizes={}
def check(label,v):
 assert v,label
 checks.append(label)
def read(path,h=None,size=None):
 p=Path(path)
 check('finite metadata domain '+str(p),p.is_relative_to(C)or(str(p)==RECEIPT and h==RECEIPT_SHA))
 b=p.read_bytes();digest=hashlib.sha256(b).hexdigest()
 check('bounded authenticated metadata '+str(p),len(b)<=32*2**20 and(h is None or h==digest)and(size is None or len(b)==size))
 assert str(p)not in checked or checked[str(p)]==digest
 checked[str(p)]=digest;read_sizes[str(p)]=len(b)
 assert sum(read_sizes.values())<=128*2**20
 return b
def ref(path,h):return {'path':str(path),'sha256':h}
def readref(value):return read(value['path'],value['sha256'],value.get('bytes'))
def doc(value):return json.loads(readref(value))
generation_ref=ref(G/'source-generation.json','3096f6fa23c7f533bcd0a9496c1b29fcae73d987f99fbd6a87502a78c114986a')
generation=doc(generation_ref)
source=ref(D/'binding-source-v1/build.draft03.py','696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b')
rootref=ref(C/'persistent-string-promotion-v13-binding-builder-root-source-review-v2.json','fab9f2afed4e1c87d2015cca6683adf11d4d145f22fd3095591e010ceebb5898')
peerref=ref(D/'binding-independent-v1/review.json','de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e')
check('exact generation schema/source/root',generation['schema']=='promotion_v13_retry_binding_root_source_generation_v1'and generation['source']==source and generation['root_source_clearance']==rootref)
check('generation source-only outputs/no authority',generation['actual_source_records_written']is True and all(generation[k]is False for k in [*F,'actual_prepare_or_capture_executed','root_prepared_history_issued','runtime_admission']))
root,peer=doc(rootref),doc(peerref)
check('binder root/peer source joins',root['issuer']=='root'and root['independent_source_review']==peerref and root['source']==peer['source']==source)
for name,record in [('root',root),('peer',peer)]:
 check(name+' exact finite checked source map',record['checked_files']=={source['path']:source['sha256']})
 check(name+' source-only positive clearance',record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in F))
raw=readref(source);tree=ast.parse(raw)
calls={v.func.id if isinstance(v.func,ast.Name)else v.func.attr if isinstance(v.func,ast.Attribute)else '<dynamic>'for v in ast.walk(tree)if isinstance(v,ast.Call)}
check('pure binder has no physical/time/production operation',not(calls&{'open','read_bytes','read_text','write_bytes','write_text','stat','lstat','mkdir','iterdir','exec','eval','__import__','Popen','system','now','utcnow','prepare','materialize','make_provider','main'}))
base_source=read(E/'persistent-string-promotion-boundary-selection-v10-draft/binding-source-v1/build.draft02.py','0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58')
oldtree,newtree=ast.parse(base_source),copy.deepcopy(tree)
for t in (oldtree,newtree):
 found=[]
 for node in t.body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in {'D','DRIVER'}:
   found.append(node.targets[0].id);node.value=ast.Constant(value='ONLY_REVIEWED_D_OR_DRIVER_SLOT')
 check('exact two reviewed source retarget slots '+str(len(checks)),sorted(found)==['D','DRIVER'])
check('all other binder AST conserved',ast.dump(oldtree,include_attributes=False)==ast.dump(newtree,include_attributes=False))
for oldnode in ast.parse(base_source).body:
 if isinstance(oldnode,(ast.FunctionDef,ast.ClassDef)):
  newnode=next(v for v in tree.body if type(v)is type(oldnode)and v.name==oldnode.name)
  check('complete function/class bytes unchanged '+oldnode.name,ast.get_source_segment(base_source.decode(),oldnode)==ast.get_source_segment(raw.decode(),newnode))
n={'__name__':'_independent_pure_existing_binding_rederivation'}
exec(compile(raw,source['path'],'exec'),n)
metadata={p:read(p,h)for p,h in generation['source_metadata_input_pins'].items()}
params=doc(generation['parameters'])
check('exact already-issued parameter hash',generation['parameters']==ref(G/'parameters.json','755f31017db1d0b63667e0276f069c878c8af507963f46e655980b8baf71314c'))
check('source parameters retain explicit prefix/completeness assertion',params['prefix']==n['FIXED']['prefix']and params['root_confirms_complete_serial_history']is True and all(params[k]is False for k in F))
obs=json.loads(metadata[params['source_observation']['path']])
check('source observation exact descriptor',params['source_observation']==ref(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json','cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'))
check('recorded source chronology',n['utc'](obs['recorded_utc'])<=n['utc'](params['recorded_utc'])<=n['utc'](generation['recorded_utc'])and n['utc'](root['recorded_utc'])<=n['utc'](params['recorded_utc']))
expected_metadata={v['path']:v['sha256']for v in n['FIXED'].values()}
expected_metadata[params['source_observation']['path']]=params['source_observation']['sha256']
for key in ['provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review']:
 value=obs[key];expected_metadata[value['path']]=value['sha256']
config=json.loads(metadata[obs['configuration']['path']])
for key in ['combined_source_root','combined_source_peer','materializer_root','materializer_peer']:
 value=config['known_source_anchors'][key];expected_metadata[value['path']]=value['sha256']
check('generation exact closed20 metadata input domain',len(expected_metadata)==20 and generation['source_metadata_input_pins']==expected_metadata)
check('root and peer required input pins exact fixed9 plus driver',root['required_input_pins']==peer['required_input_pins']=={v['path']:v['sha256']for v in list(n['FIXED'].values())+[n['DRIVER']]})
rebound,recompanion,reconservation=n['build_records'](params,metadata)
binding_ref=ref(D/'boundary-bindings.draft.json','77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011')
companion_ref=ref(D/'history-selection.json','856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7')
binding_raw=read(binding_ref['path'],binding_ref['sha256'],3126408)
companion_raw=read(companion_ref['path'],companion_ref['sha256'],252862)
check('generation exact output descriptor joins',generation['actual_binding']==binding_ref and generation['actual_history_selection']==companion_ref)
check('entire actual binding bytes reproduced',rebound==binding_raw)
check('entire actual companion bytes reproduced',recompanion==companion_raw)
check('entire pure conservation report reproduced',n['same'](reconservation,generation['conservation']))
binding=n['strict'](binding_raw);companion=n['strict'](companion_raw)
base=json.loads(metadata[n['FIXED']['base']['path']]);old=json.loads(metadata[n['FIXED']['old_history']['path']]);prefix=json.loads(metadata[n['FIXED']['prefix']['path']]);vectors=json.loads(metadata[n['FIXED']['vectors']['path']])
decl=json.loads(metadata[obs['declaration']['path']]);census=json.loads(metadata[obs['stat_census']['path']])
changed={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids','archive_representation'}
check('exact17-field binding and five designated changes',len(binding)==17 and set(binding)==set(base)and {k for k in binding if not n['same'](binding[k],base[k])}==changed)
for field in sorted(set(base)-changed):check('unchanged binding field '+field,n['same'](binding[field],base[field]))
check('binding uses exact issued timestamp',binding['recorded_utc']==params['recorded_utc'])
check('exact15721 selection with no new leaves',binding['input_refs']==decl['input_refs']and len(binding['input_refs'])==15721)
prior_review=doc(ref(O/'actual-resolved-metadata-independent-v1/review.json','7f04e1ff16fb6d6955b6646f348305991332ad5929802e5cf4218f9d2b922e0b'))
check('prior selection validator authenticates same declaration',prior_review['actual_resolved_metadata_validation_passed']is True and prior_review['observed_metadata']['declaration.json']==obs['declaration'])
check('mandatory syntax freeze retained',binding['input_refs'].get(str(E/'name-string-preparation-v7-syntax-candidate-v1/freeze.json'))=='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c')
check('advisory byte census conserved without stat',sum(row['size']for row in census['rows'].values())==census['physical_bytes']==reconservation['physical_bytes_stat_only']==1879160269)
sessions=[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576]
check('exact13 historical jobs and original11 unchanged',binding['post_disposition_jobs']==companion['jobs']==prefix['jobs']and len(prefix['jobs'])==13 and prefix['jobs'][:11]==base['post_disposition_jobs'])
check('ordered sessions and single genuine null preserved',[j['session_id']for j in prefix['jobs']]==sessions and sum(j['session_id']is None for j in prefix['jobs'])==1 and companion['post_disposition_sessions']==sorted(x for x in sessions if x is not None)and companion['null_session_retained']is True)
check('exact704 leaders preserving original585',companion['leaders']==vectors['leaders']and len(companion['leaders'])==companion['leader_count']==704 and companion['leaders'][:585]==old['leaders'])
controls=vectors['required_absent_pids']
check('exact68 controls and no accidental exec599',binding['all_known_control_pids']==companion['control_pids']==prefix['all_known_control_pids']==controls and len(controls)==companion['control_count']==68 and controls==sorted(set(controls))and 599 not in controls)
check('source prefix remains incomplete historical support',prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False and prefix['proof_acceptance']is prefix['full_port_complete']is False)
parts=json.loads(metadata[n['FIXED']['parts']['path']]);receipt=json.loads(metadata[n['FIXED']['decoder_receipt']['path']]);whole=base['archive_representation']['whole']
normalized=[{'path':str(Path(n['FIXED']['parts']['path']).parent/part['name']),'sha256':part['sha256'],'bytes':part['bytes']}for part in parts['parts']]
check('exact successful three-part representation',binding['archive_representation']=={'mode':'parts','whole':whole,'parts':normalized}and [p['bytes']for p in normalized]==[50331648,50331648,49558822]and sum(p['bytes']for p in normalized)==150222118)
check('parts join historical receipt/selection/advisory sizes',whole['path']not in binding['input_refs']and all(receipt['outputs'][p['path']]==binding['input_refs'][p['path']]==p['sha256']and census['rows'][p['path']]['size']==p['bytes']for p in normalized))
check('companion exact binding and root observation joins',companion['binding']==binding_ref and companion['source_observation']==params['source_observation'])
check('companion exact historical support joins',companion['source_history_support']==n['FIXED']['prefix']and companion['source_vectors_support']==n['FIXED']['vectors']and companion['source_peer']==n['FIXED']['prefix_peer'])
check('companion exact authenticated20 metadata read map',companion['checked_metadata_files']==expected_metadata)
check('companion no operational history or payload authority',all(companion[k]is False for k in [*F,'root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','actual_prepare_executed','selected_payload_contents_read','current_process_absence_observed']))
tool=json.loads(read(G/'tool-return.json'));actual=tool['result'];stdout=n['strict'](actual['output'])
argv='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B verification/cloud/evidence/persistent-string-promotion-v13-next-selection-root-binder-v1/review-and-generate.py'
check('retained actual generator command arguments',tool['tool']=='exec_command'and tool['arguments']=={'cmd':argv,'workdir':str(R),'max_output_tokens':2000})
check('actual generation terminal42dab4 completed exit0',actual['chunk_id']=='42dab4'and actual['exit_code']==0 and 'session_id'not in actual)
check('actual stdout exact source-generation/binding/companion pins',stdout['generation']==generation_ref and stdout['binding']==binding_ref and stdout['history_selection']==companion_ref and stdout['root_binder_source_review']==rootref)
check('actual stdout exact sizes and false full acceptance',stdout['binding_bytes']==len(binding_raw)==3126408 and stdout['history_selection_bytes']==len(companion_raw)==252862 and stdout['source_only']is True and stdout['full_port_complete']is False)
result={'schema':'promotion_v13_retry_actual_binding_metadata_independent_review_v1','source_generation_review_passed':True,'blocking_findings':[],'generation':generation_ref,'source':source,'root_source_review':rootref,'independent_source_review':peerref,'binding':binding_ref,'history_selection':companion_ref,'parameters':generation['parameters'],'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'entire_stored_binding_and_companion_bytes_reproduced':True,'entire_pure_conservation_report_reproduced':True,'root_parameters_reused_without_new_timestamp_or_history_assertion':True,'unchanged_binding_field_count':12,'input_count':15721,'physical_bytes_stat_only':1879160269,'ordinary_jobs':13,'leaders':704,'controls':68,'genuine_null_session_retained':True,'actual_generator_terminal':'42dab4 exit0','actual_generator_command':argv,'selected_payloads_read_or_statted':False,'archive_bytes_read_or_decoded':False,'provider_or_operational_consumer_executed':False,'actual_target_writes':False,'root_outputs_modified':False,'new_history_or_timestamp_issued':False,'runtime_admission':False,'complete_final_phase_budget_admitted':False,**F}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(HERE/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':ref(HERE/'review.json',hashlib.sha256(b).hexdigest()),'checks':len(checks),'metadata_pins':len(checked),'binding_and_companion_byte_identical':True,'actual_target_writes':False,**F},sort_keys=True))
