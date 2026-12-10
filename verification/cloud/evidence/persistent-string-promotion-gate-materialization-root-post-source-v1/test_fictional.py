"""True-hash fictional terminal/output integration; no actual writer, scan or gate reads."""
import copy,datetime,hashlib,json,os,shlex,stat,tempfile
from pathlib import Path
H=Path(__file__).parent;S={'__name__':'_source_test'};exec(compile((H/'review.py').read_bytes(),str(H/'review.py'),'exec'),S)
checks=[]
def check(name,accept,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,AssertionError,FileExistsError)as e:
        if accept:raise
        checks.append({'name':name,'accepted':False,'error_type':type(e).__name__,'error':str(e)})
    else:
        assert accept,name+' unexpectedly accepted';checks.append({'name':name,'accepted':True})
def source(pair):
    p,h=pair;assert p.stat().st_size<64*2**20;raw=p.read_bytes();assert S['digest'](raw)==h,str(p);return raw
W=S['module'](source(S['WRITER']),S['WRITER'][0]);P=S['module'](source(S['POST']),S['POST'][0]);M=S['module'](source((W['MATERIALIZER'],W['MATERIALIZER_SHA'])),W['MATERIALIZER'])
SOURCE_PAIRS=[S[k]for k in ('WRITER','WRITER_REVIEW','POST','COMMAND','GUARD_COMMAND','TERMINAL')]+[(W['MATERIALIZER'],W['MATERIALIZER_SHA']),(W['MATERIALIZER_REVIEW'],W['MATERIALIZER_REVIEW_SHA'])]
SOURCE_BYTES={str(p):source((p,h))for p,h in SOURCE_PAIRS}
plan_ref=M['ref']('plan');plan_raw=source((Path(plan_ref['path']),plan_ref['sha256']));plan=json.loads(plan_raw)
base_ref=plan['base_plan'];base_raw=source((Path(base_ref['path']),base_ref['sha256']));base=json.loads(base_raw)
SOURCE_BYTES[plan_ref['path']]=plan_raw;SOURCE_BYTES[base_ref['path']]=base_raw
def stamp(n):return '2035-01-01T00:%02d:%02d+00:00'%(n//60,n%60)
class FictionalBytes:
    def __init__(self):self.buffers=dict(SOURCE_BYTES);self.checked={}
    def put(self,p,value,raw=None):
        raw=S['encode'](value)if raw is None else raw;self.buffers[str(p)]=raw;return S['ref'](p,S['digest'](raw))
    def raw(self,r):
        p,h=S['descriptor'](r);raw=self.buffers[str(p)];assert S['digest'](raw)==h,('fictional true hash',str(p));self.checked[str(p)]=h;return raw
    def doc(self,r):return S['strict'](self.raw(r))
def fake_identity(size):return {'mode':stat.S_IFREG|0o644,'uid':1,'gid':1,'dev':1,'ino':2,'nlink':1,'size':size,'mtime_ns':3,'ctime_ns':4}
def observed(p,h,raw):return {'path':str(p),'expected_sha256':h,'bytes_observed':len(raw),'observed_sha256':h,'completed':True,'identity':fake_identity(len(raw)),'ancestors':{str(a):{'mode':stat.S_IFDIR|0o755,'dev':1,'ino':5,'nlink':2}for a in Path(p).parents},'error':None}
def fixture(mutation=None,async_session=False):
    r=FictionalBytes();F=S['FALSE'];E=S['E'];cloud=S['C'];fr=E/'FICTIONAL_ROOT_POST_ONLY'
    pin=lambda p:S['ref'](p,S['digest'](r.buffers[str(p)]))
    rootdis=r.put(fr/'root-disposition.json',{'fictional':True,**F})
    binding={k:False for k in M['BINDING_KEYS']};binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc=stamp(0),input_refs={rootdis['path']:rootdis['sha256']},auditor_bundle={'root_disposition':rootdis},post_disposition_jobs=[],all_known_control_pids=[9,5])
    binding_ref=r.put(fr/'binding.json',binding)
    history={'schema':'persistent_string_promotion_post_disposition_history_v7','fictional':True,**F};history_ref=r.put(W['HISTORY'],history)
    original={k:False for k in W['PREPARATION_FIELDS'].split()};original.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=history_ref,complete_input_refs={**binding['input_refs'],history_ref['path']:history_ref['sha256']},leaders=[{'pid':9},{'pid':5}],required_absent_pids=[7,2],latest_history_utc=stamp(0),post_disposition_sessions=[72360,87689],archive_representation={'fictional':True})
    original_ref=r.put(W['DEST']/'preparation-result.json',original)
    capsule={k:None for k in W['CAPSULE_FIELDS'].split()};capsule.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',recorded_utc=stamp(0),original_binding=binding_ref,original_preparation=original_ref,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,**F)
    for k in ('source','root_source_review','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):capsule[k]=r.put(fr/(k+'.json'),{'fictional_anchor':k,**F})
    capsule['input_refs']={p:S['digest'](raw)for p,raw in r.buffers.items()if p not in (str(S['POST'][0]),str(S['COMMAND'][0]),str(S['GUARD_COMMAND'][0]),str(S['TERMINAL'][0]))}
    cr=r.put(W['CAPSULE'],capsule)
    report={k:None for k in W['BOUNDARY_FIELDS'].split()};report.update(recorded_utc=stamp(0),checked_files={**capsule['input_refs'],cr['path']:cr['sha256']},final_root_absence=capsule['final_absence'],actual_boundary_review_passed=True,blocking_findings=[],compiler_launch_authorized=False,**F);rr=r.put(W['REPORT'],report)
    pins={**report['checked_files'],rr['path']:rr['sha256']}
    prep={k:False for k in W['PREPARATION_ACCEPTANCE_FIELDS'].split()};prep.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',recorded_utc=stamp(0),checked_files={v['path']:v['sha256']for v in (original_ref,history_ref,capsule['preparation_collection'])},preparation_result=original_ref,history=history_ref,tool_terminal_collection=capsule['preparation_collection'],actual_tool_session=None,actual_tool_terminal_collected=True,actual_tool_terminal_exit_code=0,actual_full_preparation_accepted=True,exact_reviewed_dispatch_and_full_collection_verified=True,both_complete_input_pass_journals_verified=True,input_count=len(binding['input_refs']),input_bytes_per_pass=len(r.raw(rootdis)),complete_input_count_with_history=len(original['complete_input_refs']))
    pr=r.put(W['PREPARATION_ACCEPTANCE'],prep)
    boundary={'schema':'persistent_string_promotion_final_boundary_root_terminal_acceptance_v1','issuer':'root','recorded_utc':stamp(0),'capsule':cr,'independent_boundary_review':rr,'tool_terminal_collection':r.put(W['BOUNDARY_COLLECTION'],{'fictional':True}), 'actual_tool_terminal_reviewed':True,'actual_boundary_terminal_accepted':True,**F};br=r.put(W['BOUNDARY_ACCEPTANCE'],boundary)
    request={'schema':'persistent_string_promotion_gate_materialization_root_request_v1','issuer':'root','issued_utc':stamp(1),'source':S['ref'](*S['WRITER']),'root_source_review':S['ref'](*S['WRITER_REVIEW']),'capsule':cr,'independent_boundary_review':rr,'preparation_root_acceptance':pr,'boundary_root_acceptance':br,'one_shot':True,'serial_slot_assigned':True,'no_intervening_command_jobs':True,'late_gate_utc_after_capture_authorized':True,**F};qr=r.put(W['REQUEST'],request)
    observations=[observed(p,h,r.buffers[p])for p,h in sorted(pins.items())]
    inventory={o['path']:{k:o[k]for k in ('path','expected_sha256','identity','ancestors')}for o in observations}
    sourceargs={'argv':[str(S['WRITER'][0]),S['WRITER'][1],qr['sha256']],'source':S['ref'](*S['WRITER']),'bootstrap_source_observation':observed(*S['WRITER'],r.buffers[str(S['WRITER'][0])]),**F}
    metadata_refs=[S['ref'](*S['WRITER']),qr,S['ref'](*S['WRITER_REVIEW']),S['ref'](W['MATERIALIZER_REVIEW'],W['MATERIALIZER_REVIEW_SHA']),S['ref'](W['MATERIALIZER'],W['MATERIALIZER_SHA']),cr,rr,original_ref,binding_ref,pr,br]
    metadata=[observed(v['path'],v['sha256'],r.buffers[v['path']])for v in metadata_refs]
    issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':stamp(4),'one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':capsule['final_absence'],'independent_boundary_review':rr,**F}
    gate={'schema':'persistent_string_promotion_root_recovery_one_shot_schedule_v7','issuer':'root','issued_utc':stamp(4),'one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'all_command_receipts_listed':True,'plan':M['ref']('plan'),'base_plan':plan['base_plan'],'guard':M['ref']('guard'),'launcher':M['ref']('outer'),'recipe_sha256':base['recipe']['sha256'],'expected_request_sha256':base['expected_request_sha256'],'concrete_recipe':base['concrete_recipe'],'command_argv':base['command_argv'],'resource_contract':base['resource_contract'],'destinations':plan['destinations'],'source_root_review':M['ref']('source_root'),'source_peer_review':M['ref']('source_peer'),'input_refs':pins,'auditor_bundle':binding['auditor_bundle'],'post_disposition_history':history_ref,'fresh_root_absence':capsule['final_absence'],'independent_boundary_review':rr,**F}
    gr=r.put(W['GATE'],gate)
    checked={'gate':gr,'issued_utc':stamp(4),'intervening_sessions':original['post_disposition_sessions'],'leaders':original['leaders'],'required_absent_pids':original['required_absent_pids'],'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,'auditor_root_disposition':rootdis,'root_assertion_scope':'Explicit complete finite serial history and one-shot root slot; no proof or reusable-origin acceptance.',**F}
    result={'schema':'persistent_string_promotion_v8_materialized_boundary_v1','gate':gate,'gate_ref':gr,'history':history,'history_ref':history_ref,'checked_boundary':checked,'guard_source':M['ref']('guard'),'guard_arguments':[str(W['GATE']),gr['sha256']],'root_reviewed_exact_buffer_dispatch_still_required':True,'actual_guard_invoked':False,'physical_identity_or_current_absence_observed':False,'compiler_launch_authorized':False,**F}
    docs={'source_arguments':sourceargs,'inventory':inventory,'declared_input_refs':pins,'issuance':issuance,'materialization_result':result,'gate':gate,'metadata_capture':metadata,'checked_input_refs':copy.deepcopy(pins)}
    logs={'first-pass.jsonl':b''.join(S['compact'](o)for o in observations),'second-pass.jsonl':b''.join(S['compact'](o)for o in observations)}
    outcome={'schema':'persistent_string_promotion_gate_materialization_outcome_v1','started_utc':stamp(2),'finished_utc':stamp(5),'source_arguments':sourceargs['argv'],'root_request':qr,'declared_input_refs':None,'captured_input_count':len(pins),'captured_input_bytes':sum(len(r.buffers[p])for p in pins),'second_full_read_count':len(pins),'final_identity_check_count':len(pins),'full_production_prepare_returned':True,'full_production_materialize_returned':True,'gate_written':True,'fixed_outputs_complete':True,'files':{},'error':None,'traceback':None,'failure_observation':None,'root_terminal_attestations_bound':True,'actual_boundary_tool_terminal_independently_verified_by_writer':False,'history_rewritten':False,'actual_guard_invoked':False,'compiler_launch_authorized':False,**F}
    f={'docs':docs,'logs':logs,'outcome':outcome,'read':r,'request_ref':qr,'reviewed_at':stamp(7)}
    if mutation:mutation(f)
    filenames={'source_arguments':'source-arguments.json','inventory':'input-inventory.json','declared_input_refs':'declared-input-refs.json','first-pass.jsonl':'first-pass.jsonl','second-pass.jsonl':'second-pass.jsonl','issuance':'issuance.json','materialization_result':'materialization-result.json','gate':None,'metadata_capture':'metadata-capture.json','checked_input_refs':'checked-input-refs.json'}
    for k,name in filenames.items():outcome['files'][k]=r.put(W['GATE']if k=='gate'else W['ATTEMPT']/name,docs.get(k),logs.get(k))
    outcome['declared_input_refs']=outcome['files']['declared_input_refs'];stdout=S['compact'](outcome).decode();r.put(W['ATTEMPT']/'outcome.json',outcome,stdout.encode())
    argv=list(json.loads(SOURCE_BYTES[str(S['COMMAND'][0])])['argv']);argv[-1]=qr['sha256'];args={'cmd':shlex.join(argv),'workdir':str(S['ROOT']),'yield_time_ms':1000,'max_output_tokens':6000}
    final={'chunk_id':'fictional-terminal','wall_time_seconds':1.0,'exit_code':0,'original_token_count':1,'output':stdout}
    start={'tool':'exec_command','arguments':args,'tool_result':final};polls=[];session=None
    if async_session:
        session=999999;start['tool_result']={'chunk_id':'fictional-start','wall_time_seconds':1,'original_token_count':0,'output':'','session_id':session}
        polls=[{'tool':'write_stdin','arguments':{'session_id':session,'chars':'','yield_time_ms':1000,'max_output_tokens':6000},'tool_result':final,'recorded_utc':stamp(6)}]
    last=polls[-1]if polls else start;collection={'schema':'persistent_string_promotion_gate_materialization_actual_tool_terminal_collection_v1','recorded_utc':stamp(6),'session_id':session,**{k:last[k]for k in ('tool','arguments','tool_result')},'start':start,'collections':polls,'direct_tool_terminal_collected':True,**F}
    f.update(collection=collection,collection_ref=r.put(S['COLLECTION'],collection));return f
def run(f):return S['verify'](f['read'],W,P,M,f['collection_ref'],f['request_ref'],f['reviewed_at'])
check('full true-hash fictional synchronous metadata integration',True,lambda:run(fixture()))
check('full true-hash fictional asynchronous actual-return-shape integration',True,lambda:run(fixture(async_session=True)))
mutations=[('outcome bool count',lambda f:f['outcome'].update(captured_input_count=True)),('missing second full pass',lambda f:f['outcome'].update(second_full_read_count=0)),('writer asserted guard execution',lambda f:f['outcome'].update(actual_guard_invoked=True)),('writer asserted proof',lambda f:f['outcome'].update(proof_acceptance=True)),('writer extra outcome field',lambda f:f['outcome'].update(extra=False)),('writer failure observation',lambda f:f['outcome'].update(failure_observation={})),('future collection chronology',lambda f:f.update(reviewed_at=stamp(3))),('stale gate issuance',lambda f:f.update(reviewed_at=stamp(125))),('incomplete first journal',lambda f:f['logs'].update({'first-pass.jsonl':b''})),('incomplete second journal',lambda f:f['logs'].update({'second-pass.jsonl':b''})),('journal row order',lambda f:f['logs'].update({'second-pass.jsonl':b''.join(reversed(f['logs']['second-pass.jsonl'].splitlines(keepends=True)))})),('checked map omission',lambda f:f['docs']['checked_input_refs'].pop(next(iter(f['docs']['checked_input_refs'])))),('materialized result extra key',lambda f:f['docs']['materialization_result'].update(extra=False)),('materialized changed leader order',lambda f:f['docs']['materialization_result']['checked_boundary']['leaders'].reverse()),('materialized hidden proof authority',lambda f:f['docs']['materialization_result']['checked_boundary'].update(proof_acceptance=True)),('gate extra field',lambda f:f['docs']['gate'].update(extra=False)),('gate wrong source root',lambda f:f['docs']['gate']['source_root_review'].update(sha256='f'*64)),('issuance future of completion',lambda f:f['docs']['issuance'].update(issued_utc=stamp(6))),('metadata incomplete',lambda f:f['docs']['metadata_capture'].pop()),('source argument change',lambda f:f['docs']['source_arguments']['argv'].append('extra'))]
for name,change in mutations:check(name,False,lambda change=change:run(fixture(change)))
def change_collection(change,async_session=False):
    f=fixture(async_session=async_session);change(f['collection']);f['collection_ref']=f['read'].put(S['COLLECTION'],f['collection']);return run(f)
for name,change,async_session in [('nonzero actual terminal',lambda c:c['tool_result'].update(exit_code=1),False),('persisted exit not actual terminal',lambda c:c['tool_result'].pop('exit_code'),False),('top arguments not final poll',lambda c:c.update(arguments=c['start']['arguments']),True),('wrong reviewed command',lambda c:c['start']['arguments'].update(cmd='fictional wrong argv'),False),('session omitted',lambda c:c.update(session_id=None),True),('extra full11 field',lambda c:c.update(extra=False),False),('wrong schema adapter input',lambda c:c.update(schema='other'),False),('poll contains input chars',lambda c:c['collections'][0]['arguments'].update(chars='x'),True)]:check(name,False,lambda change=change,async_session=async_session:change_collection(change,async_session))
def tamper_journal(change):
    def edit(f):
        rows=[S['strict'](v)for v in f['logs']['second-pass.jsonl'].splitlines()];change(rows[0]);f['logs']['second-pass.jsonl']=b''.join(S['compact'](v)for v in rows)
    return run(fixture(edit))
for name,change in [('journal mismatched hash',lambda o:o.update(observed_sha256='f'*64)),('journal boolean size',lambda o:o.update(bytes_observed=True)),('journal incomplete bit',lambda o:o.update(completed=False)),('journal inode mutation',lambda o:o['identity'].update(ino=999)),('journal ancestor omission',lambda o:o['ancestors'].pop('/')),('journal error hidden',lambda o:o.update(error={})),('journal extra field',lambda o:o.update(extra=False))]:check(name,False,lambda change=change:tamper_journal(change))
def physical_tests():
    with tempfile.TemporaryDirectory(prefix='root-post-fictional-')as td:
        p=Path(td)/'metadata.json';raw=b'{"fictional":true}\n';p.write_bytes(raw);ref=S['ref'](p,S['digest'](raw));reader=S['Metadata']();assert reader.raw(ref)==raw;reader.finish()
        check('real tiny metadata hash mismatch',False,lambda:S['Metadata']().raw({**ref,'sha256':'f'*64}))
        alias=Path(td)/'alias.json';alias.symlink_to(p);check('metadata symlink refusal',False,lambda:S['Metadata']().raw(S['ref'](alias,S['digest'](raw))))
        p.write_bytes(raw+b' ');check('metadata second identity detects mutation',False,reader.finish)
        q=Path(td)/'exclusive.json';S['write_exclusive'](q,raw);check('exclusive output refuses overwrite',False,lambda:S['write_exclusive'](q,raw))
check('real tiny metadata complete hash and final identity',True,physical_tests)
check('strict duplicate JSON refusal',False,lambda:S['strict'](b'{"x":1,"x":2}'))
check('strict nonfinite JSON refusal',False,lambda:S['strict'](b'{"x":NaN}'))
result={'schema':'persistent_string_promotion_gate_root_post_source_fictional_checks_v1','source_only':True,'checks':checks,'check_count':len(checks),'all_passed':True,'scope':'true-hash fictional metadata integration, unchanged full11 validator; no full prepare/materialize/payload replay, actual writer records, scan or dispatch','actual_writer_or_guard_invoked':False,**S['FALSE']}
print(json.dumps(result,sort_keys=True,indent=2))
