"""Source and explicitly authorized retained-metadata authoring; never run worker/main."""
import ast,collections,difflib,hashlib,json
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud';E=CLOUD/'evidence'
H=E/'persistent-string-promotion-generation5-preservation-source-v1';OLD=E/'persistent-string-promotion-generation4-preservation-source-v2';META=E/'persistent-string-promotion-generation5-preservation-metadata-v1'
BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5');OUTER=E/'persistent-string-promotion-actual-launch-v5';DEST=E/'persistent-string-promotion-failure-v5'
ROOT_DISPOSITION=CLOUD/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json'
def digest(b):return hashlib.sha256(b).hexdigest()
def read_checked(p,d):
 b=p.read_bytes();assert digest(b)==d,str(p);return b
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(p,b):
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':digest(b)}
def save(p,v):return put(p,enc(v))
root_sha='e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014'
root=json.loads(read_checked(ROOT_DISPOSITION,root_sha))
meta_pins={'history.json':'f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113','generation-census.json':'880145b5d063505a23953e5a546226924eab283a487530e78c748ba67bf24483','marker-pins.json':'75acea23a6bd921c30d86d899d26ed69f83cea611717c242234521897338a783','declared-command-inputs.json':'e1b11937745e2ba50530d0e37de91be2d72752de912632778d4ead5f0dc81687'}
meta={n:json.loads(read_checked(META/n,d))for n,d in meta_pins.items()};history=meta['history.json'];census=meta['generation-census.json'];markers=meta['marker-pins.json'];declared=meta['declared-command-inputs.json']
assert len(history['leaders'])==466 and len(history['required_absent_pids'])==38 and history['new_controls']==[105111,105113,105114,105115,105205]
assert (census['file_count'],census['directory_count_including_root'],census['regular_file_bytes'])==(12411,718,99085223)
assert root['actual_tool_session']==73700 and root['actual_tool_terminal_exit_code']==1 and root['command_receipt_count']==115
pins={};metadata_read={str(ROOT_DISPOSITION):root_sha,**{str(META/n):d for n,d in meta_pins.items()}}
def merge(path,digest_value):
 path=str(path);assert Path(path).is_absolute()and '..'not in Path(path).parts and len(digest_value)==64 and all(c in '0123456789abcdef'for c in digest_value)
 assert path not in pins or pins[path]==digest_value,('conflicting declared hash',path)
 pins[path]=digest_value
for p,d in root['checked_files'].items():merge(p,d)
for original,ref in root['retained_copies'].items():
 assert root['checked_files'][original]==ref['sha256'];merge(original,ref['sha256']);merge(ref['path'],ref['sha256'])
merge(ROOT_DISPOSITION,root_sha)
for n,d in meta_pins.items():merge(META/n,d)
def retained(original):
 ref=root['retained_copies'][str(original)];b=read_checked(Path(ref['path']),ref['sha256']);assert len(b)==ref['bytes'];metadata_read[ref['path']]=ref['sha256'];return json.loads(b)
result=retained(BUILD/'partial-extension-result.json');assert result['status']=='not_passed'and len(result['commands'])==115
input_union={};raw_union={};leaders=[];statuses=collections.Counter();receipts=[]
def union(target,p,d):assert p not in target or target[p]==d;target[p]=d
for item in result['commands']:
 p=Path(item['receipt']);assert root['retained_copies'][str(p)]['sha256']==item['receipt_sha256'];r=retained(p);receipts.append(r);leaders.append(r['leader']);statuses[r['status']]+=1;union(raw_union,str(p),item['receipt_sha256'])
 for q,d in r['inputs'].items():union(input_union,q,d)
 for q,d in r['evidence_files'].items():
  assert Path(q).name==q and q not in ('.','..');union(raw_union,str(p.parent/q),d)
expected_receipts=[{'label':x['label'],'path':x['receipt'],'sha256':x['receipt_sha256']}for x in result['commands']]
assert declared['command_receipts']==expected_receipts
declared_receipts={x['path']:x['sha256']for x in expected_receipts}
assert input_union==declared['declared_inputs']and raw_union=={**declared['declared_raw_evidence'],**declared_receipts}
assert len(input_union)==951 and len(declared['declared_raw_evidence'])==574 and len(raw_union)==689 and leaders==history['new_leaders']
assert statuses=={'command_passed_not_proof_accepted':114,'resource_stopped':1}
for p,d in {**input_union,**raw_union}.items():merge(p,d)
last=receipts[-1];assert result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0'
assert last['exit_code']==-15 and last['failure']=='RuntimeError: wall time cap'and last['elapsed_seconds']==300.10398433799855 and last['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}]
assert last['policy']['timeout_seconds']==300 and last['policy']['rss_cap_bytes']==4*2**30 and last['policy']['reserve_bytes']==7*2**30
assert last['evidence_files']['command.log']=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
assert len(markers['checked_files'])==689
kinds=collections.Counter()
for p,d in markers['checked_files'].items():
 q=Path(p);assert q.parent==BUILD/'compiled'and q.suffix=='.json';b=read_checked(q,d);metadata_read[p]=d;kinds[json.loads(b)['kind']]+=1;merge(p,d)
assert kinds=={'compiled':112,'reused_partial_certificate':577}
SOURCE=ROOT/'rocq/AguaLArenaPoolCopy0.v';failed_source_sha='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
loop_sha='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6';old_loop_sha='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
for p,d in [(SOURCE,failed_source_sha),(BUILD/SOURCE.name,failed_source_sha),(ROOT/'rocq/AguaLArenaPoolCopy0Loop.v',loop_sha),(BUILD/'AguaLArenaPoolCopy0Loop.v',loop_sha),(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v',old_loop_sha)]:merge(p,d)
outcome=retained(OUTER/'outer-outcome.json');merge(outcome['root_gate_path'],outcome['root_gate_sha256'])
collection_path=E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json';collection_sha='f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80';collection=json.loads(read_checked(collection_path,collection_sha));metadata_read[str(collection_path)]=collection_sha;merge(collection_path,collection_sha)
assert [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==history['actual_tool_chunks']and len(history['actual_tool_chunks'])==20
template_path=E/'persistent-string-promotion-gate-materialization-source-v2/guard-command-template.json';template_sha='a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3';template=json.loads(read_checked(template_path,template_sha));merge(template_path,template_sha)
old_recipe=json.loads((OLD/'launch-recipe.json').read_bytes())
for name in ('python','runner'):merge(old_recipe[name]['path'],old_recipe[name]['sha256'])
source=read_checked(OLD/'worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89').decode();tree=ast.parse(source)
def key(n):return ast.dump(n,include_attributes=False)
def aname(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
values={'BUILD':repr(str(BUILD)),'OUTER':repr(str(OUTER)),'DEST':repr(str(DEST)),'FAILED':repr(root['failure_receipt']['path']),'SOURCE':repr(str(SOURCE)),'COLLECTION':repr(str(collection_path)),'TEMPLATE':repr(str(template_path)),'HISTORY':repr(str(META/'history.json'))}
values={k:'Path('+v+')'for k,v in values.items()};values['PINS']='{Path(p):h for p,h in '+repr(dict(sorted(pins.items())))+'.items()}'
lines=source.encode().splitlines(keepends=True);offsets=[0]
for line in lines:offsets.append(offsets[-1]+len(line))
edits=[]
for n in tree.body:
 k=aname(n)
 if k in values:edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(k+' = '+values[k]).encode()))
assert len(edits)==len(values);new=source.encode()
for a,b,v in sorted(edits,reverse=True):new=new[:a]+v+new[b:]
new=new.decode()
changes={"collection['session_id']==35992":"collection['session_id']==73700","['ba9796','5395b5','1e266d','f50154']":repr(history['actual_tool_chunks']),"result['status']=='not_passed' and receipt['status']=='command_failed' and receipt['exit_code']==1":"result['status']=='not_passed' and receipt['status']=='resource_stopped' and receipt['exit_code']==-15","len(absence['groups'])==236":"len(absence['groups'])==351","len(history['leaders'])==349 and len(history['required_absent_pids'])==25 and history['new_controls']==[81687,81689,81690,81691,81694]":"len(history['leaders'])==466 and len(history['required_absent_pids'])==38 and history['new_controls']==[105111,105113,105114,105115,105205]","len(result['commands'])==113 and result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0Loop'":"len(result['commands'])==115 and result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0'","need('Not convertible' in (FAILED.parent/'command.log').read_text(),'unexpected source failure')":"need(receipt['failure']=='RuntimeError: wall time cap' and receipt['elapsed_seconds']==300.10398433799855 and receipt['policy']['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and receipt['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}] and sha(FAILED.parent/'command.log')=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855','unexpected supervised wall-time failure')","len(markers) == 687":"len(markers) == 689","for x in markers) == 110":"for x in markers) == 112","==12391":"==12411","==716":"==718","==97118530":"==99085223","persistent_string_promotion_failed_generation_preservation_v4":"persistent_string_promotion_failed_generation_preservation_v5","'outer_session': 35992":"'outer_session': 73700","'successful_markers': 687":"'successful_markers': 689","'fresh_compiles': 110":"'fresh_compiles': 112","compile688 AguaLArenaPoolCopy0Loop.v:87 Not convertible":"compile690 AguaLArenaPoolCopy0.v: supervised300s wall-time cap; command exit-15, no diagnostic source line"}
for a,b in changes.items():assert new.count(a)==1,a;new=new.replace(a,b)
before_defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};after=ast.parse(new);after_defs={n.name:n for n in after.body if isinstance(n,ast.FunctionDef)}
assert set(before_defs)==set(after_defs)and len(before_defs)==16
assert all(key(before_defs[k])==key(after_defs[k])for k in before_defs if k!='main')
rest=lambda t:[key(n)for n in t.body if aname(n)not in values and not(isinstance(n,ast.FunctionDef)and n.name=='main')]
assert rest(tree)==rest(after)
old_block=source[source.index('    before = inventory(controls)'):source.index("    report = {'schema':")];new_block=new[new.index('    before = inventory(controls)'):new.index("    report = {'schema':")]
for a,b in [('==12391','==12411'),('==716','==718'),('==97118530','==99085223')]:old_block=old_block.replace(a,b)
assert old_block==new_block
worker=put(H/'worker.py',new.encode());loader=put(H/'exact-source-dispatch-guard.py.txt',read_checked(OLD/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'))
exact_inputs={**pins,worker['path']:worker['sha256'],loader['path']:loader['sha256']};worker_argv=[old_recipe['python']['path'],'-I','-B','-c',(H/'exact-source-dispatch-guard.py.txt').read_text(),worker['path'],worker['sha256']]
runner_argv=old_recipe['runner_command_argv'][:old_recipe['runner_command_argv'].index('--input')];runner_argv[runner_argv.index('--evidence')+1]='/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1'
for p in sorted(exact_inputs):runner_argv+=['--input',p]
outputs=[str(DEST/n)for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
for p in outputs:runner_argv+=['--output',p]
runner_argv+=['--',*worker_argv]
recipe={**old_recipe,'schema':'persistent_string_promotion_generation5_preservation_source_recipe_v1','destination':str(DEST),'exact_input_sha256':dict(sorted(exact_inputs.items())),'expected_output_paths':outputs,'history':{'path':str(META/'history.json'),'sha256':meta_pins['history.json']},'failed_proof_history':{'path':str(META/'history.json'),'sha256':meta_pins['history.json']},'job_evidence_root':'/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1','worker':worker,'loader':loader,'worker_command_argv':worker_argv,'runner_command_argv':runner_argv,'future_root_admission':{**old_recipe['future_root_admission'],'all_required_control_pids':history['required_absent_pids'],'fresh_complete_leader_scan_count':466}}
assert recipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
recipe_ref=save(H/'launch-recipe.json',recipe)
save(H/'complete-control-pins.json',{'checked_files':dict(sorted(pins.items())),'metadata_files_read':metadata_read,'declared_command_input_count':len(input_union),'declared_receipt_and_raw_evidence_count':len(raw_union),'marker_count':689,'runtime_payload_bytes_opened_or_hashed':False,'actual_worker_or_archive_executed':False,'proof_acceptance':False,'full_port_complete':False})
save(H/'conservation.json',{'unchanged_non_main_functions':sorted(k for k in before_defs if k!='main'),'changed_assignments':sorted(values),'main_literal_or_terminal_predicate_changes':changes,'archive_readback_padding_and_reinventory_bytes_identical_except_census':True,'other_module_AST_identical':True,'SOURCE_directly_in_PINS':pins[str(SOURCE)]==failed_source_sha,'canonical_and_staged_Loop_pin':loop_sha,'retained_before_Loop_pin':old_loop_sha,'proof_acceptance':False,'full_port_complete':False})
put(H/'main-delta.diff',''.join(difflib.unified_diff(ast.get_source_segment(source,before_defs['main']).splitlines(True),ast.get_source_segment(new,after_defs['main']).splitlines(True),fromfile='worker-v4-main',tofile='worker-v5-main')).encode())
print(json.dumps({'worker':worker,'recipe':recipe_ref,'worker_pins':len(pins),'runner_inputs':len(exact_inputs),'commands':115,'markers':689,'history_leaders':466,'history_controls':38,'actual_worker_or_archive_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
