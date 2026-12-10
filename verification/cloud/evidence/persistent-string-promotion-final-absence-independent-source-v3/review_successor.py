"""Independent path-only collector review and output-only adapted fixture replay."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v3';OLD=E/'persistent-string-promotion-final-absence-source-v2';O=E/'persistent-string-promotion-final-absence-independent-source-v3'
checked={};cases=[]
def read(p,d=None):
    p=Path(p);raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def check(name,value):assert value,name;cases.append(name)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
new=read(H/'collector.py','79a99e9ce7cc32608148042bb069d8728119a59d1dae9741115fdbab8b954f8a');old=read(OLD/'collector.py','423b0228894163350559e8e8160626582ed82ccd6caeae52696c9f31e00559ac');a,b=ast.parse(old),ast.parse(new);check('same module node count',len(a.body)==len(b.body))
changed=[]
for x,y in zip(a.body,b.body):
    if ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False):
        check('changed node is one matching assignment',isinstance(x,ast.Assign)and isinstance(y,ast.Assign)and ast.dump(x.targets[0])==ast.dump(y.targets[0]));changed.append(x.targets[0].id)
check('exact seven path assignments only',changed==['SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','RECOVERY'])
fa={n.name:ast.dump(n,include_attributes=False)for n in a.body if isinstance(n,ast.FunctionDef)};fb={n.name:ast.dump(n,include_attributes=False)for n in b.body if isinstance(n,ast.FunctionDef)}
check('all ten function ASTs unchanged',len(fa)==10 and fa==fb)
scope={'__name__':'_source_review_not_main','__file__':str(H/'collector.py')};exec(compile(new,str(H/'collector.py'),'exec',dont_inherit=True,optimize=0),scope)
expected={'SELF':H/'collector.py','OUT':E/'persistent-string-promotion-final-absence-v2','ACTIVATION':C/'persistent-string-promotion-final-absence-root-disposition-v3.json','ROOT_REVIEW':C/'persistent-string-promotion-final-absence-root-source-review-v3.json','PREPARED':E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','HISTORY':E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json','RECOVERY':E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py'}
for name,p in expected.items():check('fixed successor path '+name,scope[name]==p)
check('same recovery bytes in V8 and V9 locations',read(scope['RECOVERY'],scope['RECOVERY_SHA'])==read(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py',scope['RECOVERY_SHA']))
for p,d in scope['SOURCE_PINS'].items():read(p,d)
check('unchanged six-source bootstrap closure',len(scope['SOURCE_PINS'])==6 and str(scope['RECOVERY'])in scope['SOURCE_PINS'])
command=doc(H/'command-template.json','01b20f032c563d03e0a675ca71b4c87f8073fbb4bac2f1fcc41431424fbc6233');prior_command=doc(OLD/'command-template.json','deb3d6ecd0fcd315f878ca82da035735312042560e5be15939ddd4aa3d5c1c4b')
argv=command['argv'];check('exact nine command arguments',len(argv)==9)
check('selected interpreter and isolated exact loader unchanged',argv[:5]==prior_command['argv'][:5])
check('actual source and duplicate source hashes fixed',argv[5]==str(scope['SELF'])and argv[6]==argv[7]==hashlib.sha256(new).hexdigest())
check('only final activation digest remains null',argv[-1]is None and all(x is not None for x in argv[:-1]))
loader=read(H/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694');check('template embeds exact unchanged loader bytes',argv[4].encode()==loader)
activation=doc(H/'root-disposition-template.json','1823862f310774add81960b94c620392072059f442db3918a8d43a3b33e07818')
check('closed ten-field activation template',set(activation)==set(scope['ACTIVATION_FIELDS'].split())and len(activation)==10)
check('inert activation time and actual assertions',activation['issued_utc']is None and activation['actual_preparation_accepted']is False and activation['no_intervening_command_jobs']is False)
check('inert activation source selection',activation['source']=={'path':str(scope['SELF']),'sha256':hashlib.sha256(new).hexdigest()})
check('inert future root/preparation descriptors',activation['root_source_review']=={'path':str(scope['ROOT_REVIEW']),'sha256':None}and activation['prepared_result']=={'path':str(scope['PREPARED']),'sha256':None})
contract=doc(H/'terminal-collection-contract.json','2fa6f01bfeb3006aebea451237d0e8e626641e035c7c27f0788c69a1da35a1c1')
expected_fields='schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()
check('complete eleven-field actual terminal collection contract',len(contract['collection_fields'])==11 and set(contract['collection_fields'])==set(expected_fields))
check('agreed first-actual collection schema and path',contract['collection_schema']=='persistent_string_promotion_final_absence_actual_tool_terminal_collection_v1'and contract['collection_path']==str(E/'persistent-string-promotion-final-absence-root-launch-v2/tool-terminal-collection.json'))
check('strict raw7 projection13 activation10 prepared14 counts',all(contract[k]==v for k,v in [('raw_report_field_count',7),('absence_projection_field_count',13),('root_activation_field_count',10),('preparation_result_field_count',14)]))
main=next(n for n in b.body if isinstance(n,ast.FunctionDef)and n.name=='main');outcome=next(n.value for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in n.targets));keys=[n.value for n in outcome.keys]
check('complete unchanged nineteen-field stdout outcome contract',len(keys)==19 and set(keys)==set(contract['outcome_fields']))
check('fixed successful outcome and activation paths',contract['outcome_path']==str(scope['OUT']/'outcome.json')and contract['root_activation_path']==str(scope['ACTIVATION']))
check('no invented actual collection or activation',all(contract[k]is None for k in ['actual_command_request','actual_root_activation','actual_terminal_collection'])and contract['actual_scan_performed']is False)
check('schema-only adapter preserves pinned full post validator',contract['schema_only_collection_adapter_permitted']is True and contract['unchanged_post_validator']=={'path':str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'),'sha256':'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'})
check('all first poll terminal returns required and exit zero',contract['all_start_poll_terminal_returns_required']is True and contract['terminal_exit_code_required']==0)

adaptations=[]
for name,needle,replacement,result_name,expected_name,count_key,count in [
 ('test-fictional.py',"with(H/'fictional-results.json').open('xb')as f:","with(Path("+repr(str(O/'author-fictional-results.json'))+")).open('xb')as f:",'author-fictional-results.json','fictional-results.json','total',45),
 ('test-successor-paths.py',"p=H/'successor-path-results.json';","p=Path("+repr(str(O/'author-successor-path-results.json'))+");",'author-successor-path-results.json','successor-path-results.json','count',13)]:
    raw=read(H/name);source=raw.decode();check('unique output-only replay adaptation '+name,source.count(needle)==1);adapted=source.replace(needle,replacement)
    original_functions=[ast.dump(n,include_attributes=False)for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];adapted_functions=[ast.dump(n,include_attributes=False)for n in ast.parse(adapted).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
    check('all fixture definitions unchanged '+name,original_functions==adapted_functions)
    p=O/('replay-'+name)
    with p.open('x')as f:f.write(adapted)
    exec(compile(adapted,str(p),'exec',dont_inherit=True,optimize=0),{'__name__':'__main__','__file__':str(p)})
    result_bytes=read(O/result_name);author=read(H/expected_name);check('byte-identical replay result '+name,result_bytes==author);check('reproduced expected author case count '+name,json.loads(result_bytes)[count_key]==count)
    adaptations.append({'source':str(H/name),'source_sha256':hashlib.sha256(raw).hexdigest(),'replay_source':str(p),'replay_sha256':hashlib.sha256(adapted.encode()).hexdigest(),'only_changed_text':{'before':needle,'after':replacement},'result':str(O/result_name),'result_sha256':hashlib.sha256(result_bytes).hexdigest(),'byte_identical_to_author':True})
summary={'schema':'persistent_string_promotion_final_absence_v3_independent_successor_checks_v1','independent_check_count':len(cases),'checks':cases,'changed_assignments':changed,'unchanged_function_count':10,'author_fictional_cases_reproduced':45,'author_successor_path_cases_reproduced':13,'all_author_results_byte_identical':True,'output_only_replay_adaptations':adaptations,'checked_files':dict(sorted(checked.items())),'actual_scan':False,'actual_prepared_or_activation_read':False,'actual_resource_or_toolchain_calls':False,'proof_acceptance':False,'full_port_complete':False}
result=save(O/'independent-results.json',summary);print(json.dumps({'result':result,'independent_checks':len(cases),'author_cases':58,'actual_scan':False,'full_port_complete':False},sort_keys=True))
