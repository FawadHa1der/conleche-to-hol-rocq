"""Finite source/template inspection only; never follow actual evidence refs."""
import ast
import hashlib
import json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v1'
P=E/'persistent-string-promotion-gate-materialization-lifecycle-independent-source-v1'
checked={};checks=[]
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(p,expected=None):
    raw=p.read_bytes();h=digest(raw)
    assert expected is None or expected==h,(str(p),h)
    checked[str(p)]=h;return raw
def doc(p,expected=None):return json.loads(read(p,expected))
def check(label,condition):assert condition,label;checks.append(label)
def defs(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def dump(n):return ast.dump(n,include_attributes=False)
source=H/'materialize.py';raw=read(source,'8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4');tree=ast.parse(raw);sd=defs(tree)
base_path=E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py'
base=read(base_path,'abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e');bd=defs(ast.parse(base))
build=ast.parse(read(H/'build_source.py'))
helpers=ast.literal_eval(next(n.value.func.value for n in build.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='HELPERS'for t in n.targets))).split()
check('exact21 conserved capture helper selection',len(helpers)==21)
for name in helpers:check('complete capture helper AST conserved: '+name,dump(sd[name])==dump(bd[name]))
additions=read(H/'writer_additions.py','1209afe90b1146a074489e6fd87a1aca1eadbdb74fff03dfe0ef013b04301ad4');ad=defs(ast.parse(additions))
for name,n in ad.items():check('assembled addition complete AST matches: '+name,dump(sd[name])==dump(n))
check('no unreviewed function definitions',set(sd)==set(helpers)|set(ad))
imports={alias.name for n in tree.body if isinstance(n,ast.Import)for alias in n.names}
check('imports restricted to declared standard library',imports==set('datetime hashlib json math os re stat sys traceback'.split()))
check('only Path imported from pathlib',[(n.module,[a.name for a in n.names])for n in tree.body if isinstance(n,ast.ImportFrom)]==[('pathlib',['Path'])])
check('only physical reader/writer os operations',set(n.func.attr for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and isinstance(n.func.value,ast.Name)and n.func.value.id=='os')=={'open','fstat','read','close','fsync'})
ns={'__name__':'_nonmain_source_inspection'};exec(compile(raw,str(source),'exec'),ns)
paths={'SELF':source,'ATTEMPT':E/'persistent-string-promotion-gate-materialization-v1','REQUEST':C/'persistent-string-promotion-gate-materialization-root-request-v1.json','ROOT_REVIEW':C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json','CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json','REPORT':E/'persistent-string-promotion-final-boundary-review-v1/independent-final-boundary-review.json','PREPARATION_ACCEPTANCE':C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json','BOUNDARY_ACCEPTANCE':C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v1.json','BOUNDARY_COLLECTION':E/'persistent-string-promotion-final-boundary-review-root-launch-v1/tool-terminal-collection.json','DEST':E/'persistent-string-promotion-boundary-bindings-v9','HISTORY':E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json','GATE':E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json','MATERIALIZER':E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py','MATERIALIZER_REVIEW':C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json'}
for name,p in paths.items():check('exact fixed source path '+name,ns[name]==p)
check('same finite capture caps',(ns['MAX_FILES'],ns['MAX_LEAF'],ns['MAX_TOTAL'])==(8192,256*2**20,2*2**30))
check('fixed canonical Python and hash',ns['PYTHON']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and ns['PYTHON_SHA']=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
for name,count in [('REQUEST_FIELDS',15),('CAPSULE_FIELDS',20),('PREPARATION_ACCEPTANCE_FIELDS',24),('BOUNDARY_ACCEPTANCE_FIELDS',10),('PREPARATION_FIELDS',14),('BOUNDARY_FIELDS',19)]:check('closed field count '+name,len(set(ns[name].split()))==len(ns[name].split())==count)
materializer_raw=read(paths['MATERIALIZER'],'b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5')
materializer_root=doc(paths['MATERIALIZER_REVIEW'],'d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec')
check('writer fixes cleared V4 source hash',ns['MATERIALIZER_SHA']==digest(materializer_raw))
check('root V4 clearance is source-only and pins exact V4',materializer_root['issuer']=='root'and materializer_root['source_review_passed']is True and materializer_root['blocking_findings']==[]and materializer_root['checked_files'][str(paths['MATERIALIZER'])]==ns['MATERIALIZER_SHA']and materializer_root['proof_acceptance']is False and materializer_root['full_port_complete']is False)
check('writer fixes exact V4 root clearance hash',ns['MATERIALIZER_REVIEW_SHA']==checked[str(paths['MATERIALIZER_REVIEW'])])
pins=doc(H/'v4-source-pins.json')
check('assembler exact2 V4 descriptors',pins=={'materializer':{'path':str(paths['MATERIALIZER']),'sha256':ns['MATERIALIZER_SHA']},'materializer_root_source_review':{'path':str(paths['MATERIALIZER_REVIEW']),'sha256':ns['MATERIALIZER_REVIEW_SHA']}})
conservation=doc(H/'reader-conservation.json')
check('author conservation names and source',conservation['conserved_definitions']==helpers and conservation['source']=={'path':str(source),'sha256':digest(raw)}and conservation['complete_definition_AST_conservation']is True)
old_command=doc(E/'persistent-string-promotion-boundary-preparation-source-v2/command-template.json')
loader=read(H/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
command=doc(H/'command-template.json');guard_command=doc(H/'guard-command-template.json')
prefix=[ns['PYTHON'],'-I','-B','-c',loader.decode()]
check('exact frozen buffer-loader reused',old_command['argv'][:5]==prefix)
check('writer exact9 argv with only issued request hash missing',command['argv']==prefix+[str(source),digest(raw),digest(raw),None])
check('writer command fixed cwd and request path',command['cwd']==str(R)and command['root_request_path']==str(paths['REQUEST']))
guard=E/'run-persistent-string-promotion-guard-v9.py';guard_raw=read(guard,'bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e')
outer=E/'launch-persistent-string-promotion-actual-v9.py';outer_raw=read(outer,'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
check('guard exact9 argv and fixed V9 gate path',guard_command['argv']==prefix+[str(guard),digest(guard_raw),str(paths['GATE']),None])
check('guard and outer fixed previously reviewed descriptors',guard_command['guard']=={'path':str(guard),'sha256':digest(guard_raw)}and guard_command['outer']=={'path':str(outer),'sha256':digest(outer_raw)})
check('no direct outer dispatch template',str(outer)not in guard_command['argv']and guard_command['outer_route']=='only unchanged guard checked-frame handoff; no direct outer command')
for label,value in [('writer',command),('guard',guard_command)]:
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):check(label+' inert '+key,value[key]is False)
request=doc(H/'root-request-template.json')
check('root request exact15 fields',set(request)==set(ns['REQUEST_FIELDS'].split()))
check('root request pins exact assembled source',request['source']=={'path':str(source),'sha256':digest(raw)})
for key in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized','proof_acceptance','full_port_complete'):check('root template inert '+key,request[key]is False)
for key in ('issued_utc','root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance'):check('root template unissued '+key,request[key]is None)
terminal=doc(H/'terminal-collection-contract.json');old_terminal=doc(E/'persistent-string-promotion-boundary-preparation-source-v2/terminal-collection-contract.json')
for key in ('collection_fields','start_fields','poll_fields','all_start_poll_terminal_returns_required','expected_argv_origin','schema_only_collection_adapter_permitted','stdout_encoding','terminal_exit_code_required','unchanged_post_validator'):check('terminal unchanged '+key,terminal[key]==old_terminal[key])
check('full11 actual collection schema',len(terminal['collection_fields'])==11 and terminal['collection_schema']=='persistent_string_promotion_gate_materialization_actual_tool_terminal_collection_v1')
check('terminal fixed collection and outcome',terminal['collection_path']==str(E/'persistent-string-promotion-gate-materialization-root-launch-v1/tool-terminal-collection.json')and terminal['outcome_path']==str(paths['ATTEMPT']/'outcome.json'))
main=sd['main'];outcome=next(n.value for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in n.targets))
check('terminal exact25 successful outcome fields',terminal['successful_outcome_fields']==[ast.literal_eval(k)for k in outcome.keys]and len(outcome.keys)==25)
check('terminal exact10 successful evidence files',terminal['successful_file_keys']==['source_arguments','inventory','declared_input_refs','first-pass.jsonl','second-pass.jsonl','issuance','materialization_result','gate','metadata_capture','checked_input_refs'])
check('root actual review needed before guard',terminal['root_actual_review_required_before_guard_dispatch']is True and terminal['actual_gate_materialization_accepted']is False and terminal['history_rewrite_permitted']is False)
for name,count in [('protocol',50),('attestations',37)]:
    actual=read(P/('author-'+name+'.stdout'));original=read(H/'attempt02'/(name+'.stdout'))
    check('author '+name+' replay byte-identical',actual==original)
    check('author '+name+' final count',json.loads(actual)['check_count']==count and json.loads(actual)['all_passed']is True)
result={'schema':'persistent_string_promotion_gate_writer_independent_source_checks_v1','checked_files':checked,'check_count':len(checks),'checks':checks,'all_passed':True,'actual_input_descriptors_followed':False,'actual_capture_scan_or_gate_or_guard_invoked':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
