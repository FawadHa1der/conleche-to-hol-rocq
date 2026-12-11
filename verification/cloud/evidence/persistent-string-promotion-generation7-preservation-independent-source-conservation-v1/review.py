"""Independent static G7/G6 preservation conservation; no target functions or payload reads."""
import argparse,ast,copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-independent-source-conservation-v1'
p=argparse.ArgumentParser();p.add_argument('--author-manifest',required=True);p.add_argument('--manifest-sha',required=True);p.add_argument('--author-freeze',required=True);p.add_argument('--freeze-sha',required=True);args=p.parse_args()
checked={};checks=[]
def ck(v,label):
 assert v,label
 checks.append(label)
def read(p,d):
 raw=Path(p).read_bytes();actual=hashlib.sha256(raw).hexdigest();ck(actual==d,'SHA '+str(p));checked[str(p)]=actual;return raw
def save(p,v):
 raw=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
oldw=E/'persistent-string-promotion-generation6-preservation-source-v1/worker.py'
neww=E/'persistent-string-promotion-generation7-preservation-source-v1/worker.py'
oldl=E/'persistent-string-promotion-generation6-preservation-root-source-v1/launch.py'
newl=E/'persistent-string-promotion-generation7-preservation-root-source-v1/launch.py'
ow=read(oldw,'c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode()
nw=read(neww,'edaedfd4218799ced487473592ff69edce6a8aa361cf7da2288981d68b8eb0ee').decode()
ol=read(oldl,'9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d').decode()
nl=read(newl,'1c0d8fe03c40f8f211b014b4ea0074ac0fbe4f9ac7224d00d0adc83c973be70d').decode()
manifest=json.loads(read(args.author_manifest,args.manifest_sha));freeze=json.loads(read(args.author_freeze,args.freeze_sha))
ck(any(type(v)is dict and v.get('path')==args.author_manifest and v.get('sha256')==args.manifest_sha for v in freeze.values()),'author freeze joins exact manifest')
def funcs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
owd,nwd,old,nld=map(funcs,(ow,nw,ol,nl))
ck(set(owd)==set(nwd)and len(owd)==16,'same16 worker definitions')
for n in set(owd)-{'main'}:ck(owd[n]==nwd[n],'worker helper byte-identical '+n)
ck(set(old)==set(nld)and len(old)==8,'same8 launcher definitions')
for n in set(old)-{'main'}:ck(old[n]==nld[n],'launcher helper byte-identical '+n)
worker_changes=[
("collection['session_id']==70628 and [x['tool_result']['chunk_id'] for x in [collection['start'],*collection['collections']]]==['fcfa63', '56550b', '3783ba', 'f9ae8f', 'a367fe', '53318d', '8aa122']","collection['session_id']==48634 and [x['tool_result']['chunk_id'] for x in [collection['start'],*collection['collections']]]==['9c7cf9', '945b4f', '9a35e0', 'e98a5f', 'd92acb']"),
("result['status']=='not_passed' and receipt['status']=='resource_stopped' and receipt['exit_code']==-15","result['status']=='not_passed' and receipt['status']=='command_failed' and receipt['exit_code']==1"),
("len(absence['groups'])==467","len(absence['groups'])==585"),
("len(history['leaders'])==582 and len(history['required_absent_pids'])==47 and history['new_controls']==[132226, 132228, 132229, 132230, 132233]","len(history['leaders'])==703 and len(history['required_absent_pids'])==64 and history['new_controls']==[166343, 166345, 166346, 166347, 166363]"),
("len(result['commands'])==115 and result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0'","len(result['commands'])==118 and result['commands'][-1]['label']=='compile_AguaLArenaNameStringPromotionPreparation'"),
("receipt['failure']=='RuntimeError: wall time cap' and receipt['elapsed_seconds']==300.14434465199884 and receipt['policy']['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and receipt['stop_action']==[{'pid': 132797, 'signal': 15, 'start_ticks': 4915789}] and sha(FAILED.parent/'command.log')=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855','unexpected supervised wall-time failure'","receipt['failure']=='RuntimeError: nonzero command exit' and receipt['elapsed_seconds']==0.6428923299972666 and receipt['policy']['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and 'stop_action' not in receipt and sha(FAILED.parent/'command.log')=='80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980','exact retained compiler failure differs'"),
("len(markers) == 689 and sum(x['kind'] == 'compiled' for x in markers) == 112","len(markers) == 692 and sum(x['kind'] == 'compiled' for x in markers) == 115"),
("sum(v['kind']=='file' for v in generation)==12411 and sum(v['kind']=='directory' for v in generation)==718 and sum(v['size'] for v in generation if v['kind']=='file')==99063667","sum(v['kind']=='file' for v in generation)==12441 and sum(v['kind']=='directory' for v in generation)==721 and sum(v['size'] for v in generation if v['kind']=='file')==97433822"),
("'schema': 'persistent_string_promotion_failed_generation_preservation_v6'","'schema': 'persistent_string_promotion_failed_generation_preservation_v7'"),
("'outer_session': 70628, 'outer_exit_code': 1, 'successful_markers': 689","'outer_session': 48634, 'outer_exit_code': 1, 'successful_markers': 692"),
("'original_partial_reuse': 577, 'fresh_compiles': 112","'original_partial_reuse': 577, 'fresh_compiles': 115"),
("'failure': 'compile690 AguaLArenaPoolCopy0.v: supervised300s wall-time cap; command exit-15, no diagnostic source line'","'failure': 'compile693 AguaLArenaNameStringPromotionPreparation.v: syntax error at retained line121; command exit1, no supervised stop action'")]
launcher_changes=[
("len(history['leaders'])==582 and len(history['required_absent_pids'])==47,'complete582/47 history'","len(history['leaders'])==703 and len(history['required_absent_pids'])==64,'complete703/64 history'"),
("evidence/persistent-string-promotion-failure-v6","evidence/persistent-string-promotion-failure-v7"),
("persistent-string-promotion-generation6-preservation-jobs-v1","persistent-string-promotion-generation7-preservation-jobs-v1"),
("promotion_generation6_preservation_start_v1","promotion_generation7_preservation_start_v1"),
("promotion_generation6_preservation_outer_outcome_v1","promotion_generation7_preservation_outer_outcome_v1"),
("promotion_generation6_preservation_preflight_v1","promotion_generation7_preservation_preflight_v1")]
for label,before,after,changes in [('worker',owd['main'],nwd['main'],worker_changes),('launcher',old['main'],nld['main'],launcher_changes)]:
 expected=before
 for a,b in changes:
  ck(expected.count(a)==1,label+' exact one independently enumerated main substitution')
  expected=expected.replace(a,b)
 ck(expected==after,label+' whole main bytes equal independent reconstruction')
 ck(ast.dump(ast.parse(expected),include_attributes=False)==ast.dump(ast.parse(after),include_attributes=False),label+' complete main AST reconstruction')
 inverse=after
 for a,b in reversed(changes):ck(inverse.count(b)==1,label+' inverse literal uniqueness');inverse=inverse.replace(b,a)
 ck(inverse==before,label+' whole main byte inverse')
def assignment_map(s):
 return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
wa,wb=assignment_map(ow),assignment_map(nw)
allowed={'BUILD','OUTER','DEST','FAILED','SOURCE','PINS','COLLECTION','TEMPLATE','HISTORY'}
changed={k for k in wa if ast.dump(wa[k],include_attributes=False)!=ast.dump(wb[k],include_attributes=False)}
ck(changed==allowed,'exact9 worker module assignments')
expected_paths={
'BUILD':'/workspace/.proof-native/linux-persistent-string-promotion-v7',
'OUTER':str(E/'persistent-string-promotion-actual-launch-v7'),
'DEST':str(E/'persistent-string-promotion-failure-v7'),
'FAILED':'/workspace/.proof-native/linux-persistent-string-promotion-v7/evidence/20261211T065155-52d073415e364464aa95e3f3012abf8b/receipt.json',
'SOURCE':str(R/'rocq/AguaLArenaNameStringPromotionPreparation.v'),
'COLLECTION':str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json'),
'TEMPLATE':str(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json'),
'HISTORY':str(E/'persistent-string-promotion-generation7-preservation-metadata-v1/history.json')}
for k,v in expected_paths.items():
 call=wb[k].value;ck(isinstance(call,ast.Call)and isinstance(call.func,ast.Name)and call.func.id=='Path'and len(call.args)==1 and ast.literal_eval(call.args[0])==v,'exact worker path '+k)
pn=wb['PINS'].value;opn=wa['PINS'].value
ck(isinstance(pn,ast.DictComp)and isinstance(opn,ast.DictComp),'inherited declared runtime Path-map comprehension')
ck(ast.dump(pn.key)==ast.dump(opn.key)and ast.dump(pn.value)==ast.dump(opn.value)and len(pn.generators)==len(opn.generators)==1,'unchanged Path-map key/value/comprehension shape')
g=pn.generators[0];og=opn.generators[0]
ck(ast.dump(g.target)==ast.dump(og.target)and g.ifs==og.ifs==[]and g.is_async==og.is_async==0 and isinstance(g.iter,ast.Call)and isinstance(g.iter.func,ast.Attribute)and g.iter.func.attr=='items'and g.iter.args==[]and g.iter.keywords==[],'unchanged declared input-map iteration')
literal=g.iter.func.value;ck(isinstance(literal,ast.Dict),'literal declaration dictionary only')
declared=ast.literal_eval(literal);ck(len(declared)==len(literal.keys),'unique declared runtime path keys')
ck(all(type(p)is str and type(d)is str and len(d)==64 and all(c in '0123456789abcdef'for c in d)for p,d in declared.items()),'typed SHA declarations only; no path dereference')
ck(expected_paths['SOURCE']in declared and expected_paths['HISTORY']in declared,'declared current NameString and compact history pins present')
def projection(s,drop):
 return [ast.dump(n,include_attributes=False)for n in ast.parse(s).body if not(isinstance(n,ast.FunctionDef)and n.name=='main')and not(isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id in drop)]
ck(projection(ow,allowed)==projection(nw,allowed),'all other worker module AST unchanged')
la,lb=assignment_map(ol),assignment_map(nl);ld={k for k in la if ast.dump(la[k],include_attributes=False)!=ast.dump(lb[k],include_attributes=False)}
ck(ld=={'H','O','REVIEW'},'exact3 launcher module path bindings')
oldproj=projection(ol,ld);newproj=projection(nl,ld)
ck(len(oldproj)==len(newproj)and oldproj[1:]==newproj[1:],'all launcher non-docstring module AST otherwise unchanged')
ck(ast.get_docstring(ast.parse(ol)).replace('generation6','generation7')==ast.get_docstring(ast.parse(nl)),'launcher docstring only generation number')
# Byte-identical archive tail including pre-write freshness, complete member readback,
# metadata, nanosecond mtimes, complete gzip stream check, padding, and post inventories.
start="    need(not DEST.exists()";end="    report = "
ob=owd['main'][owd['main'].index(start):owd['main'].index(end)]
nb=nwd['main'][nwd['main'].index(start):nwd['main'].index(end)]
ck(ob==nb,'complete archive/inventory/readback/CRC/padding block byte-identical')
ck(owd['complete_gzip']==nwd['complete_gzip'],'single-gzip CRC/EOF helper byte-identical')
for phrase in ["need(seen == set(before)",'hashlib.file_digest(stream, \'sha256\')','1024 <= padding <= 11264','total % 10240 == 0','tail[-padding:] == bytes(padding)','need(after == before and sha(archive) == archive_sha']:
 ck(phrase in nb,'preserved archive invariant '+phrase)
ck("need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"in nwd['main'],'final full inventory and archive digest check preserved')
ck("'extra compressed member or trailing bytes'"in nwd['complete_gzip']and "'extra gzip payload'"in nwd['complete_gzip']and "decoder.eof and decoder.flush() == b''"in nwd['complete_gzip'],'full gzip stream envelope/padding restrictions retained')
for phrase in ["'timeout_seconds':600","'rss_cap_bytes':2*2**30","'reserve_bytes':7*2**30","'/workspace/.proof-linux/proof.lock'","memory['effective_headroom_bytes']>=9*2**30 and disk>=2*2**30","outputs,600,2*2**30,7*2**30,lock=Path(policy['lock']),interval=0.1"]:
 ck(phrase in nld['main'],'unchanged launcher resource/serial policy '+phrase)
ck(owd['validate_failed_collection']==nwd['validate_failed_collection'],'full timed failed collection validator unchanged')
# Isolate only the new presence predicate; no archive, receipt read, main or scanner invocation.
compares=[n for n in ast.walk(ast.parse(nwd['main']))if isinstance(n,ast.Compare)and isinstance(n.left,ast.Constant)and n.left.value=='stop_action'and len(n.ops)==1 and isinstance(n.ops[0],ast.NotIn)]
ck(len(compares)==1,'one exact stop_action absence predicate')
expr=compile(ast.Expression(body=copy.deepcopy(compares[0])),'<fictional presence predicate>','eval')
ck(eval(expr,{'receipt':{}})is True,'absent stop_action accepted by isolated exact predicate')
for v in (None,[],False,[{'pid':1}]):
 ck(eval(expr,{'receipt':{'stop_action':v}})is False,'present stop_action rejected regardless value')
# This subreview intentionally does not authenticate declared runtime payload pins.
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
record={'schema':'persistent_string_promotion_generation7_preservation_independent_source_conservation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','source_conservation_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'checks':checks,'check_count':len(checks),'worker':{'path':str(neww),'sha256':checked[str(neww)]},'launcher':{'path':str(newl),'sha256':checked[str(newl)]},'worker_non_main_helpers_byte_identical':15,'launcher_non_main_helpers_byte_identical':7,'worker_main_independent_reconstruction_blocks':worker_changes,'launcher_main_independent_reconstruction_blocks':launcher_changes,'worker_changed_module_assignments':sorted(changed),'launcher_changed_module_assignments':sorted(ld),'complete_archive_block_sha256':hashlib.sha256(nb.encode()).hexdigest(),'complete_archive_block_byte_identical':True,'whole_main_bytes_and_AST_reconstructed':True,'runtime_pin_declaration_count':len(declared),'current_source_declared_ref':{'path':expected_paths['SOURCE'],'sha256':declared[expected_paths['SOURCE']]},'history_declared_ref':{'path':expected_paths['HISTORY'],'sha256':declared[expected_paths['HISTORY']]},'author_manifest':{'path':args.author_manifest,'sha256':args.manifest_sha},'author_freeze':{'path':args.author_freeze,'sha256':args.freeze_sha},'scope':'Independent source conservation only. Concrete source/baseline and author manifest/freeze bytes authenticated. Full worker and launcher main changes independently reconstructed from enumerated exact substitutions; all other helper/archive logic conserved. Manifest members and declared runtime input pins are not physically followed by this subreview; parent owns their source/retained-metadata accountability. No worker/launcher/main/archive/gzip/inventory/scan/receipt or native payload operation ran. Only isolated fictional stop_action-key presence predicate evaluated. No whole-generation preservation or physical/current absence is accepted by this source review.','operational_entrypoints_executed':False,'archive_or_native_payload_read':False,'process_scan_performed':False,'whole_generation_preserved':False,'source_execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(H/'review.json',record);print(json.dumps({'review':rr,'checks':len(checks),'checked_files':len(checked),'source_conservation_review_passed':True,'declared_runtime_pin_count':len(declared),'full_port_complete':False},sort_keys=True))

