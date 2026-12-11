"""Independent final issuer source/metadata review; never execute target helpers."""
import argparse,ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v6';OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v5';D=E/'persistent-string-promotion-final-boundary-review-source-v4'
HERE=E/'persistent-string-promotion-final-boundary-review-issuer-independent-source-v6'
parser=argparse.ArgumentParser();parser.add_argument('--manifest',required=True);parser.add_argument('--manifest-sha256',required=True);parser.add_argument('--freeze',required=True);parser.add_argument('--freeze-sha256',required=True);args=parser.parse_args()
checked={};checks=[]
def check(name,value):assert value,name;checks.append(name)
def read(path,pin):
    path=Path(path);s=path.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and path.resolve(strict=True)==path and 0<s.st_size<=64*2**20
    raw=path.read_bytes();check('exact finite source/JSON metadata '+str(path),hashlib.sha256(raw).hexdigest()==pin);checked[str(path)]=pin;return raw
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
params=json.loads(read(H/'PARAMETERS.resolved.json','9be97759a1f74bb720b46348bfbd5e518bd9cedf129254c4a4f8b82648e049bc'))
refs=params['descriptors']
table={
 'binding':('persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json','6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad',E/'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'),
 'preparation_result':('persistent-string-promotion-boundary-bindings-v5/preparation-result.json','c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6',E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),
 'capture_actual_acceptance':('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json','3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1',C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),
 'absence_actual_acceptance':('persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json','cfb1dc98f7420623448142b40095578802046702599060e8fef287b65beb5893',C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json'),
 'boundary_source_root_review':('persistent-string-promotion-final-boundary-review-root-source-review-v3.json','2293062c9cdaf1e7fad20e1110b94a1240a5634fda5342e988e84ed74f0189a6',C/'persistent-string-promotion-final-boundary-review-root-source-review-v4.json'),
 'capture_source_root_review':('persistent-string-promotion-boundary-preparation-root-source-review-v5.json','6e63b1402efe838ff14d8384d0c51415a94acecf4f5a7b8aa125d3ffa8052c9c',C/'persistent-string-promotion-boundary-preparation-root-source-review-v7.json'),
 'absence_source_root_review':('persistent-string-promotion-final-absence-root-source-review-v4.json','a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221',C/'persistent-string-promotion-final-absence-root-source-review-v5.json'),
 'writer_source_root_review':('persistent-string-promotion-gate-materialization-root-source-review-v2.json','cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d',C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json'),
 'capsule_template':('capsule-template.json','b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0',D/'capsule-template.json'),
 'command_template':('command-template.json','f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31',D/'command-template.json'),
 'terminal_contract':('terminal-collection-contract.json','0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0',D/'terminal-collection-contract.json')}
check('exact parameter schema and fields',set(params)=={'schema','descriptors','absence_root_launch_directory','execution_authorization','proof_acceptance','full_port_complete'}and params['schema']=='persistent_string_promotion_boundary_root_launch_v6_source_parameters_v1')
check('exact eleven descriptor roles',set(refs)==set(table))
check('exact current absence directory',params['absence_root_launch_directory']==str(E/'persistent-string-promotion-final-absence-root-launch-v6'))
documents={}
for role,(_,_,path)in table.items():
    row=refs[role];check('fixed descriptor path '+role,set(row)=={'path','sha256'}and row['path']==str(path))
    documents[role]=json.loads(read(path,row['sha256']))
    check('false acceptance flags '+role,documents[role]['proof_acceptance']is documents[role]['full_port_complete']is False)
check('real final absence acceptance hash',refs['absence_actual_acceptance']['sha256']=='69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5')
check('real fixed boundary driver root review hash',refs['boundary_source_root_review']['sha256']=='eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec')
manifest_path=Path(args.manifest);freeze_path=Path(args.freeze)
check('author final packet stays in owned source setup',manifest_path.is_relative_to(H)and freeze_path.is_relative_to(H))
manifest=json.loads(read(manifest_path,args.manifest_sha256));freeze=json.loads(read(freeze_path,args.freeze_sha256))
check('freeze binds exact final author manifest',freeze['manifest']=={'path':str(manifest_path),'sha256':args.manifest_sha256})
check('freeze records no actual capsule or confirmation',freeze['capsule_issued']is freeze['confirmation_executed']is False and all(freeze[k]is False for k in ['execution_authorization','proof_acceptance','full_port_complete']))
mpins=manifest.get('checked_files',manifest.get('files'));check('finite nonempty author source map',type(mpins)is dict and 0<len(mpins)<=128)
allowed=set(row['path']for row in refs.values())|{str(O/'issue-capsule.py'),str(O/'confirm-boundary.py'),str(OLD/'issue-capsule.py'),str(OLD/'confirm-boundary.py')}
allowed|={str(E/'persistent-string-promotion-capture-v8-source-applicability-v1/source-applicability.json'),str(C/'persistent-string-promotion-capture-v8-source-applicability-independent-review-v1.json'),str(C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json')}
for path,pin in mpins.items():
    p=Path(path);check('author source-only member '+path,p.is_relative_to(H)or path in allowed)
    read(p,pin)
check('final packet binds production issuer',mpins.get(str(O/'issue-capsule.py'))=='68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536')
read(H/'build-companions.py','19744edc2a39e4ef689f37ff5c845bdf44484770afc6d68c148900eb3baeafb5')
old=read(OLD/'issue-capsule.py','b5a5586c2eeb7b115f0600e71b2a81729104d46d594597364db799eb5b3f588c')
new=read(O/'issue-capsule.py','68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536')
candidate=read(H/'issue-capsule.candidate.py','68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536');check('production issuer equals frozen generated candidate',candidate==new)
read(O/'confirm-boundary.py','190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7')
prior=E/'persistent-string-promotion-final-boundary-review-confirmer-independent-source-v6/review.json';read(prior,'f3e248cc76ca8bcd8e1b2cdd0b4bc09101fbfeb5eab7a5c7c96f6c51a12f0c80')
# Independent source reconstruction, without invoking the author's generator.
changes={
 'persistent-string-promotion-final-boundary-review-source-v3':'persistent-string-promotion-final-boundary-review-source-v4',
 'persistent-string-promotion-final-boundary-review-root-launch-v5':'persistent-string-promotion-final-boundary-review-root-launch-v6',
 'persistent-string-promotion-final-boundary-review-root-capsule-v5.json':'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',
 'persistent-string-promotion-final-boundary-review-v5':'persistent-string-promotion-final-boundary-review-v6',
 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json',
 'persistent-string-promotion-boundary-preparation-root-launch-v6':'persistent-string-promotion-boundary-preparation-root-launch-v8',
 'persistent-string-promotion-final-absence-root-launch-v5':'persistent-string-promotion-final-absence-root-launch-v6',
 'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json':'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json',
 'persistent-string-promotion-gate-materialization-v5':'persistent-string-promotion-gate-materialization-v6',
 'persistent-string-promotion-gate-materialization-root-request-v5.json':'persistent-string-promotion-gate-materialization-root-request-v6.json'}
for role,(oldpath,oldsha,newpath)in table.items():
    if role=='terminal_contract':continue
    changes[oldsha]=refs[role]['sha256']
    if role not in ['capsule_template','command_template']:changes[oldpath]=str(newpath.relative_to(E if role in ['binding','preparation_result']else C))
expected=old;occurrences=0
for a,b in changes.items():
    count=old.count(repr(a).encode());check('closed old literal occurs '+a,count>0);occurrences+=count
    expected=expected.replace(repr(a).encode(),repr(b).encode())
check('exact 32 literal occurrences',occurrences==32)
check('independent reconstruction matches every issuer byte',expected==new)
ot=ast.parse(old);nt=ast.parse(new)
class Delta(ast.NodeTransformer):
    def visit_Constant(self,node):
        if type(node.value)is str and node.value in changes:node.value=changes[node.value]
        return node
check('all remaining module AST unchanged',ast.dump(Delta().visit(copy.deepcopy(ot)),include_attributes=False)==ast.dump(nt,include_attributes=False))
defs=lambda tree,text:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n))for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before=defs(ot,old.decode());after=defs(nt,new.decode())
check('exact six helper definitions',set(before)==set(after)=={'add','read','doc','ref','include_review','save'})
for name in before:check('all bytes and AST preserved '+name,before[name]==after[name])
for kind in [int,bool,type(None)]:check('all numeric/boolean/null literals unchanged '+kind.__name__,[n.value for n in ast.walk(ot)if isinstance(n,ast.Constant)and type(n.value)is kind]==[n.value for n in ast.walk(nt)if isinstance(n,ast.Constant)and type(n.value)is kind])
check('no CLI added','argparse'not in new.decode()and 'sys.argv'not in new.decode())
compile(new,'<static reviewed issuer; never executed>','exec')
prepared=documents['preparation_result'];capture=documents['capture_actual_acceptance'];absence=documents['absence_actual_acceptance'];root=documents['boundary_source_root_review'];binding=documents['binding'];template=documents['capsule_template'];command=documents['command_template']
check('complete actual prepared metadata census',len(prepared)==14 and len(prepared['leaders'])==467 and len(prepared['required_absent_pids'])==42 and prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689])
check('new prepared history exact descriptor',prepared['history_ref']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'),'sha256':'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f'})
check('real accepted capture joins actual prepared result/history',capture['issuer']=='root'and capture['actual_full_preparation_accepted']is True and capture['preparation_result']==refs['preparation_result']and capture['history']==prepared['history_ref'])
check('capture acceptance joins exact binding',capture['checked_files'][refs['binding']['path']]==refs['binding']['sha256'])
check('root scan metadata acceptance/census',absence['issuer']=='root'and absence['full_actual_collection_verified']is True and absence['strict_raw_absence_reparsed']is True and absence['group_count']==467 and absence['control_pid_count']==42 and absence['actual_tool_terminal_exit_code']==0)
for role in ['boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review']:
    value=documents[role];check('root source clearance '+role,value['issuer']=='root'and value['source_review_passed']is True and value['blocking_findings']==[])
app=C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json';appsha='c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf'
check('driver root binds current V8 applicability',root['checked_files'][str(app)]==appsha)
apprecord=json.loads(read(app,appsha))
for row in [apprecord['author_record'],apprecord['independent_review']]:check('driver root binds V8 applicability support '+row['path'],root['checked_files'][row['path']]==row['sha256']and checked[row['path']]==row['sha256'])
check('template binding and preparation paths joined',template['original_binding']==refs['binding']and template['original_preparation']=={'path':refs['preparation_result']['path'],'sha256':None})
check('template source rootreview path joined',template['root_source_review']=={'path':refs['boundary_source_root_review']['path'],'sha256':None})
check('template actual collection/absence paths joined',template['preparation_collection']['path']==capture['tool_terminal_collection']['path']and template['scan_collection']['path']==absence['tool_terminal_collection']['path']and template['final_absence']['path']==absence['final_absence']['path'])
check('template remains unissued until real root action',len(template)==20 and template['input_refs']=={}and template['recorded_utc']is None and all(template[k]is False for k in ['actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete']))
check('command exact source digest route and only capsule hash null',len(command['argv'])==9 and command['argv'][5:8]==[template['source']['path'],template['source']['sha256'],template['source']['sha256']]and command['argv'][8]is None)
text=new.decode()
for label,literal in {
 'source metadata cap':'p.stat().st_size<=64*2**20',
 'finite capture and absence folder cap':'assert len(children)<=32',
 'single-link regular canonical stat identity':'q.resolve(strict=True)==q and stat.S_ISREG(s.st_mode)and s.st_nlink==1',
 'leaf and total finite caps':'assert len(pins)+2<=8192 and total<2*2**30',
 'per-leaf cap':'assert s.st_size<=256*2**20',
 'complete review map inclusion':"for path,digest in v['checked_files'].items():add(path,digest)",
 'actual accepted capture/scan':"assert accepted['actual_full_preparation_accepted']is True and scan['full_actual_collection_verified']is True",
 'all future artifacts excluded':"assert not any(p==q or p.startswith(q+'/')for p in pins for q in excluded)",
 'exclusive durable writes':"with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())",
 'strict doubled source routing':"argv[6]==argv[7]==template['source']['sha256']",
 'unchanged command caps':"'yield_time_ms':1000,'max_output_tokens':12000"}.items():check('retained '+label,literal in text and literal in old.decode())
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
review={'schema':'persistent_string_promotion_boundary_issuer_v6_independent_source_review_v1','scope':'Independent frozen final capsule issuer source review with bounded JSON metadata joins. No issuer, confirmer, generator, physical census, selected payload, process scan, boundary or proof execution.','source_review_passed':True,'blocking_findings':[],'source':{'path':str(O/'issue-capsule.py'),'sha256':checked[str(O/'issue-capsule.py')]},'author_manifest':{'path':str(manifest_path),'sha256':args.manifest_sha256},'author_freeze':{'path':str(freeze_path),'sha256':args.freeze_sha256},'prior_confirmer_review':{'path':str(prior),'sha256':checked[str(prior)]},'checked_files':dict(sorted(checked.items())),'checks':checks,'checks_count':len(checks),'all_six_helper_definitions_byte_identical':True,'independent_whole_source_reconstruction_exact':True,'literal_change_count':32,'actual_issuance_or_confirmation_executed':False,'actual_runtime_payload_or_process_reads':False,'actual_boundary_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
result=save(HERE/'review.json',review);print(json.dumps({'review':result,'checks':len(checks),'checked_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
