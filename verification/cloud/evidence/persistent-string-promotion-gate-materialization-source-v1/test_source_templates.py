"""Exact assembled-source and inert-template checks; no operational calls."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).resolve().parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(name):return json.loads((H/name).read_bytes())
checks=[]
def check(name,value):assert value,name;checks.append(name)
raw=(H/'materialize.py').read_bytes();s=sha(raw);check('fixed assembled source',s=='8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4')
tree=ast.parse(raw);nodes={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};addition=ast.parse((H/'writer_additions.py').read_bytes());newdefs=[n for n in addition.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
for n in newdefs:check('exact assembled addition '+n.name,ast.dump(n,include_attributes=False)==ast.dump(nodes[n.name],include_attributes=False))
conservation=read('reader-conservation.json');base=Path(conservation['base']['path']).read_bytes();check('fixed cleared physical reader source',sha(base)==conservation['base']['sha256']=='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e')
old={n.name:n for n in ast.parse(base).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for name in conservation['conserved_definitions']:check('conserved physical/helper AST '+name,ast.dump(old[name],include_attributes=False)==ast.dump(nodes[name],include_attributes=False))
check('no duplicate or extra callable definitions',len(nodes)==len(conservation['conserved_definitions'])+len(newdefs)==len([n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]))
scope={'__name__':'_checked_source_only'};exec(compile(raw,'<exact frozen writer source>','exec'),scope)
pins=read('v4-source-pins.json');check('fixed V4 runtime source pin',scope['MATERIALIZER_SHA']==pins['materializer']['sha256']=='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5');check('fixed V4 root source pin',scope['MATERIALIZER_REVIEW_SHA']==pins['materializer_root_source_review']['sha256']=='d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec')
main=nodes['main'];calls=[ast.unparse(n.func)for n in ast.walk(main)if isinstance(n,ast.Call)]
check('full production prepare and materialize each called directly once',calls.count("module['prepare']")==calls.count("module['materialize']")==1)
check('no production function assignment or substitution',not any(isinstance(n,ast.Subscript)and isinstance(n.ctx,ast.Store)and isinstance(n.value,ast.Name)and n.value.id=='module'for n in ast.walk(main)))
check('canonical encoded comparison for every retained field',"encode(result[k]) == encode(original[k])"in ast.unparse(nodes['compare_prepared']))
command=read('command-template.json');guard=read('guard-command-template.json');loader=(H/'exact-source-dispatch-guard.py.txt').read_bytes()
check('unchanged exact source loader',sha(loader)=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
check('writer exact9 argv',command['argv']==[scope['PYTHON'],'-I','-B','-c',loader.decode(),str(H/'materialize.py'),s,s,None])
check('writer fixed request path',command['root_request_path']==str(scope['REQUEST']))
check('guard exact9 argv and V9 pin',guard['argv']==[scope['PYTHON'],'-I','-B','-c',loader.decode(),str(E/'run-persistent-string-promotion-guard-v9.py'),'bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e',str(scope['GATE']),None])
check('guard route names reviewed outer',guard['outer']=={'path':str(E/'launch-persistent-string-promotion-actual-v9.py'),'sha256':'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'})
for label,value in [('writer',command),('guard',guard)]:check(label+' template has no authority',all(value[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
request=read('root-request-template.json');check('exact15 inert request fields',set(request)==set(scope['REQUEST_FIELDS'].split())and len(request)==15)
check('request one-shot/serial/late UTC flags remain false',all(request[k]is False for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized','proof_acceptance','full_port_complete')))
terminal=read('terminal-collection-contract.json');outcome=next(n.value for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in n.targets));fields=[ast.literal_eval(k)for k in outcome.keys]
check('terminal exactly names25 successful outcome fields',terminal['successful_outcome_fields']==fields and len(fields)==25)
check('complete11 collection with all starts and polls',len(terminal['collection_fields'])==11 and terminal['all_start_poll_terminal_returns_required']is True)
check('root must accept complete actual terminal before guard',terminal['terminal_exit_code_required']==0 and terminal['root_actual_review_required_before_guard_dispatch']is True and terminal['actual_gate_materialization_accepted']is False)
check('history not an output',terminal['history_rewrite_permitted']is False and 'history'not in terminal['successful_file_keys']and len(terminal['successful_file_keys'])==10)
check('unchanged complete post validator pinned',terminal['unchanged_post_validator']['sha256']=='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
print(json.dumps({'schema':'persistent_string_promotion_gate_writer_source_template_checks_v1','checks':checks,'check_count':len(checks),'all_passed':True,'actual_capture_scan_or_gate_invoked':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
