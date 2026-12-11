"""Independent source-only review: no operational module/main/issuer/scanner execution."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-setup-v7'
OWN=E/'persistent-string-promotion-final-absence-source-setup-independent-v7'
OLD=E/'persistent-string-promotion-final-absence-root-launch-v6'
COL=E/'persistent-string-promotion-final-absence-source-v6'
checked={}; checks=[]
def check(value,label):
    assert value,label
    checks.append(label)
def read(path,sha=None):
    raw=Path(path).read_bytes(); d=hashlib.sha256(raw).hexdigest()
    check(sha is None or d==sha,'SHA '+str(path))
    checked[str(path)]=d; return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def refuse(fn,label):
    try: fn()
    except (AssertionError,TypeError,ValueError,KeyError):checks.append(label)
    else:raise AssertionError(label)
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
manifest=doc(H/'setup-manifest.json','1ff2ff91bfd12ac53f566f36a8fd5ee7b59a5322e46572eec427cb2cf906647d')
check(len(manifest['files'])==manifest['file_count']==18,'exact finite author manifest')
for name,ref in manifest['files'].items():
    check(name==ref['path'],'descriptor path')
    check(len(read(name,ref['sha256']))==ref['bytes'],'descriptor bytes')
source=read(H/'build-launch-source.py','5eedadea2ecd4adb785d65e966c76b33cb3a50b1092b93e2ef6a2502f6b48281').decode()
tree=ast.parse(source)
selected={'digest','encode','validate_parameters','substitutions','render'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in selected]
check({n.name for n in nodes}==selected,'only selected pure generator functions')
ns={'ast':ast,'hashlib':hashlib,'json':json,'re':re}
for n in tree.body:
    if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('BASELINES','PARAMETERS'):
        ns[n.targets[0].id]=ast.literal_eval(n.value)
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected-pure-generator>','exec'),ns)
keys={'root_source_review_sha256','actual_capture_acceptance_sha256','prepared_result_sha256'}
pending=doc(H/'parameters.pending.json')
check(set(pending)==keys and all(x is None for x in pending.values()),'three genuinely unresolved parameters in frozen scaffold')
refuse(lambda:ns['validate_parameters'](pending),'null pending parameter object rejected')
fictional={k:hashlib.sha256(('fictional-only-'+k).encode()).hexdigest()for k in sorted(keys)}
check(ns['validate_parameters'](fictional)==fictional,'valid SHA-shaped fictional fixture accepted; no authenticity inferred')
for k in sorted(keys):
    for bad in (None,True,0,'','a'*63,'a'*65,'A'*64,'g'*64):
        q=dict(fictional);q[k]=bad
        refuse(lambda q=q:ns['validate_parameters'](q),'bad typed parameter '+k+repr(bad))
    q=dict(fictional);q.pop(k)
    refuse(lambda q=q:ns['validate_parameters'](q),'missing parameter '+k)
q=dict(fictional,extra='a'*64)
refuse(lambda:ns['validate_parameters'](q),'extra parameter rejected')
refuse(lambda:ns['validate_parameters']([]),'non-object parameter rejected')
root=doc(C/'persistent-string-promotion-final-absence-root-source-review-v6.json','898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a')
check(root['source_review_passed']is True and root['blocking_findings']==[],'real collector root source review clear')
check(root['source']['sha256']=='39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266','collector root binds exact source')
check(all(root[k]is False for k in ('execution_authorization','actual_process_scan_performed','proof_acceptance','full_port_complete')),'root source record grants no runtime or proof authority')
contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json','c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
check(contract['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'),'V9 contract future acceptance path')
check(contract['preparation_result_path']==str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'),'V9 preparation path')
check(len(contract['exact_fields'])==24 and contract['source_only']is True,'contract remains source only')
common={
'persistent-string-promotion-final-absence-source-v5':'persistent-string-promotion-final-absence-source-v6',
'persistent-string-promotion-final-absence-root-launch-v6':'persistent-string-promotion-final-absence-root-launch-v7',
'persistent-string-promotion-final-absence-v6':'persistent-string-promotion-final-absence-v7',
'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e':'e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c',
'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a':fictional['actual_capture_acceptance_sha256'],
'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d':fictional['prepared_result_sha256']}
issuer={
'persistent-string-promotion-boundary-bindings-v6/preparation-result.json':'persistent-string-promotion-boundary-bindings-v7/preparation-result.json',
'persistent-string-promotion-final-absence-root-disposition-v6.json':'persistent-string-promotion-final-absence-root-disposition-v7.json',
'persistent-string-promotion-final-absence-root-source-review-v5.json':'persistent-string-promotion-final-absence-root-source-review-v6.json',
'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c':'f031a455a6529ae575aa48f7eda9674c46a873c7e68c198544e8df2d5573e873',
'f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206':fictional['root_source_review_sha256']}
confirmer={
'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4':'39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266',
'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json':'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json'}
old_sessions=[35992,46479,64642,72360,73700,87689]
sessions=[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]
rendered={}; details={}
class Expected(ast.NodeTransformer):
    def __init__(self,mapping):self.mapping=mapping
    def visit_Constant(self,n):
        if type(n.value)is str and n.value in self.mapping:return ast.copy_location(ast.Constant(self.mapping[n.value]),n)
        return n
    def visit_List(self,n):
        try:value=ast.literal_eval(n)
        except (ValueError,TypeError):return self.generic_visit(n)
        if value==old_sessions:return ast.copy_location(ast.List(elts=[ast.Constant(x)for x in sessions],ctx=n.ctx),n)
        return self.generic_visit(n)
for name,extra,count in [('issue-request.py',issuer,2),('confirm-scan.py',confirmer,4)]:
    raw=read(OLD/name,ns['BASELINES'][name]);before=raw.decode()
    out,report=ns['render'](name,raw,fictional);after=out.decode();rendered[name]=after
    expected=Expected({**common,**extra}).visit(ast.parse(before))
    check(ast.dump(ast.parse(after),include_attributes=False)==ast.dump(expected,include_attributes=False),'independent AST literal reconstruction '+name)
    bdefs={n.name:ast.get_source_segment(before,n)for n in ast.parse(before).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    adefs={n.name:ast.get_source_segment(after,n)for n in ast.parse(after).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    check(len(bdefs)==count and bdefs==adefs,'all helper definitions byte conserved '+name)
    check(len(report['substitution_occurrences'])==(13 if count==2 else 9),'closed substitution key count '+name)
    check(report['inverse_substitution_byte_identical']is True,'exact inverse evidence '+name)
    check("open('xb')"in after,'exclusive output semantics '+name)
    refuse(lambda name=name,raw=raw:ns['render'](name,raw+b'\n',fictional),'modified predecessor rejected '+name)
    refuse(lambda name=name,raw=raw:ns['render'](name,raw,pending),'pending renderer rejected '+name)
    details[name]={'helper_names':sorted(bdefs),'substitution_key_count':len(report['substitution_occurrences']),'exact_inverse':True}
i=rendered['issue-request.py'];f=rendered['confirm-scan.py']
check("len(prepared)==14" in i and str(sessions).replace(' ','')in i,'issuer exact prepared shape and positive-session census')
check("accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json')"in i,'issuer joins exact accepted preparation descriptor')
check("template['no_intervening_command_jobs']=True"in i,'root serial assertion unchanged; not established by generator')
check("len(argv)==9"in i and "argv[6]==argv[7]==template['source']['sha256']"in i,'exact source-buffer loader handoff')
check("collection['session_id']is None and collection['collections']==[]"in f,'actual scan remains synchronous null-session tool protocol')
check("ns['validate_collection'](adapted,argv,outcome)"in f,'strict full11 terminal validator still called')
check("col['validate_prepared'](prepared,h,recovery,legacy)"in f,'prepared full vectors delegated unchanged to authenticated collector')
check("raw['started_utc'],raw['finished_utc']"in f and "for a,b in zip(times,times[1:])"in f,'retained scan chronology preserved')
check("recovery['utc'](prepared['latest_history_utc']),recovery['utc'](outcome['finished_utc'])"in f,'absence evaluated against retained chronology; no new scan-age invention')
check("parse_fresh_proc_stat"in f and "assert canon(absence)==canon(expected)"in f,'retained raw stat reparsing and complete absence equality preserved')
collector=read(COL/'collector.py','39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266').decode()
check('len(leaders)==585'in collector and 'len(pids)==59'in collector,'source-only 585/59 vector predicates')
check("value['history']"in collector and "hashlib.sha256(history_raw).hexdigest()==history_ref['sha256']"in collector,'complete prepared history bytes retained; genuine null row not reconstructed')
check("total_seconds()<=120"in collector,'existing activation freshness unchanged')
terminal=read(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode()
check("'direct_tool_terminal_collected proof_acceptance full_port_complete'.split()"in terminal,'full11 exact collection fields')
check("type(result.get('exit_code')) is int and result['exit_code'] == 0"in terminal,'strict primitive zero terminal exit')
check("set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}"in terminal,'timed poll fields preserved')
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
maintext=ast.get_source_segment(source,main)
check(maintext.index('validate_parameters(')<maintext.index('render(')<maintext.index('OUT.mkdir('),'validate and render complete before exclusive output directory')
check('OUT.mkdir(exist_ok=False)'in maintext,'no existing launch output overwrite')
read(Path(__file__))
record={'schema':'persistent_string_promotion_final_absence_launch_generator_independent_review_v7','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'independent source reviewer; not the V7 generator author','generator_review_passed':True,'blocking_findings':[],'generator':{'path':str(H/'build-launch-source.py'),'sha256':checked[str(H/'build-launch-source.py')]},'author_setup_manifest':{'path':str(H/'setup-manifest.json'),'sha256':checked[str(H/'setup-manifest.json')]},'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'derivation':details,'scope':{'in_memory_selected_pure_generator_functions_only':True,'rendered_operational_sources_executed':False,'rendered_operational_sources_written':False,'actual_capture_acceptance_v7_read':False,'actual_preparation_result_v7_read':False,'native_payload_read':False,'process_scan_performed':False,'source_census_predicates':{'completed_jobs':11,'positive_sessions':sessions,'leaders':585,'controls':59},'census_claim':'Source predicates and prior completed-prefix support only. Current actual V7 preparation and complete null-session history join must be authenticated after capture. No current absence claim.','parameter_semantics':'SHA shape is required; real descriptor authentication and root final two-file clearance remain separate prerequisites. Frozen pending file is historical inert scaffold; real collector root 898cc is independently authenticated here.','final_concrete_source_review_pending':True},'source_review_clearance_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=save(OWN/'review.json',record)
print(json.dumps({'review':ref,'checks':len(checks),'checked_files':len(checked),'generator_review_passed':True,'final_concrete_source_review_pending':True,'full_port_complete':False},sort_keys=True))

