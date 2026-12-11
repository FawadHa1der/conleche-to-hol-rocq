"""Root-owned writer-terminal metadata review. No guard, compiler, scan or payload replay."""
import ast,datetime,hashlib,json,math,os,re,shlex,stat,sys
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v5'
SELF=E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py'
OUT=E/'persistent-string-promotion-gate-materialization-root-post-v8'
ACCEPTANCE=C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v8.json'
COLLECTION=E/'persistent-string-promotion-gate-materialization-root-launch-v8/tool-terminal-collection.json'
WRITER=(H/'materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77')
WRITER_REVIEW=(C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json','767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e')
POST=(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
COMMAND=(H/'command-template.json','a47def7a08b10eb47190ac637f60916e5ebc1d3d1deda1d2136346eee5ce29ec')
GUARD_COMMAND=(H/'guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
TERMINAL=(H/'terminal-collection-contract.json','4648c1f9c1b1f48465da1590bad6f22c58f7921efdc6720e09e2ca7526e63cfa')
MAX_META=64*2**20;MAX_META_TOTAL=256*2**20
FALSE={'proof_acceptance':False,'full_port_complete':False}
IDENTITY='mode uid gid dev ino nlink size mtime_ns ctime_ns'.split()
OBSERVATION='path expected_sha256 bytes_observed observed_sha256 completed identity ancestors error'.split()

def need(value,message):
    if not value:raise ValueError(message)
def exact(value,fields,label):need(type(value)is dict and set(value)==set(fields.split()if type(fields)is str else fields),label+' fields')
def digest(raw):return hashlib.sha256(raw).hexdigest()
def ref(p,d):return {'path':str(p),'sha256':d}
def compact(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def same(a,b):return compact(a)==compact(b)
def integer(v,minimum=0):need(type(v)is int and v>=minimum,'primitive nonnegative integer');return v
def utc(v):
    need(type(v)is str,'UTC text');d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC offset');return d
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(v):need(type(v)is str and re.fullmatch('[0-9a-f]{64}',v)is not None,'SHA256');return v
def descriptor(v):
    exact(v,'path sha256','descriptor');p=v['path'];sha(v['sha256'])
    need(type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p
         and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical descriptor')
    return Path(p),v['sha256']
def strict(raw):
    def pairs(items):
        d={}
        for k,v in items:need(k not in d,'duplicate JSON key');d[k]=v
        return d
    def reject(v):raise ValueError('nonfinite JSON constant')
    def floating(v):
        f=float(v);need(math.isfinite(f),'finite JSON float');return f
    return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def identity(s):return {k:getattr(s,'st_'+k)for k in IDENTITY}
def parents(p):
    result={}
    for a in reversed(p.parents):
        s=a.lstat();need(stat.S_ISDIR(s.st_mode)and a.resolve(strict=True)==a,'real metadata ancestor')
        result[str(a)]={k:getattr(s,'st_'+k)for k in ('mode','dev','ino','nlink')}
    return result
def physical(p):
    a=parents(p);s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p,'canonical single-link metadata')
    need(0<=s.st_size<=MAX_META,'metadata bound before read');return identity(s),a

class Metadata:
    """Only explicit metadata descriptors are passed here; selected payload map is never traversed."""
    def __init__(self):self.checked={};self.observations={};self.cache={};self.total=0
    def raw(self,value):
        p,d=descriptor(value);key=str(p)
        if key in self.cache:need(self.checked[key]==d,'conflicting metadata pin');return self.cache[key]
        before=physical(p);self.total+=before[0]['size'];need(self.total<=MAX_META_TOTAL,'finite metadata total')
        fd=os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW);parts=[];remaining=before[0]['size']
        try:
            need(identity(os.fstat(fd))==before[0],'opened metadata identity')
            while remaining:
                b=os.read(fd,min(1048576,remaining));need(bool(b),'short metadata read');remaining-=len(b);parts.append(b)
            need(identity(os.fstat(fd))==before[0],'metadata changed while open')
        finally:os.close(fd)
        need(physical(p)==before,'metadata path changed');raw=b''.join(parts);need(digest(raw)==d,'metadata full hash')
        self.checked[key]=d;self.observations[key]=before;self.cache[key]=raw;return raw
    def doc(self,value):return strict(self.raw(value))
    def finish(self):
        for p,before in self.observations.items():need(physical(Path(p))==before,'reviewed metadata identity changed')

def module(raw,path):
    result={'__name__':'_root_post_source_only_import','__file__':str(path)}
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),result);return result
def identity_shape(value,regular):
    exact(value,IDENTITY if regular else 'mode dev ino nlink','recorded identity')
    for k,v in value.items():integer(v)
    need((stat.S_ISREG(value['mode'])if regular else stat.S_ISDIR(value['mode'])),'recorded file type')
    need(value['nlink']==1 if regular else value['nlink']>=1,'recorded link count')
    if regular:need(value['size']<=256*2**20,'recorded leaf cap')
def observation(value,path,expected,snapshot=None):
    exact(value,OBSERVATION,'complete read observation');need(value['path']==str(path)and value['expected_sha256']==sha(expected)and value['observed_sha256']==expected,'read observation hash/path')
    need(value['completed']is True and value['error']is None,'completed successful read')
    identity_shape(value['identity'],True);need(integer(value['bytes_observed'])==value['identity']['size'],'complete read bytes')
    a=value['ancestors'];need(type(a)is dict and set(a)=={str(x)for x in Path(path).parents},'complete recorded ancestor chain')
    for row in a.values():identity_shape(row,False)
    if snapshot is not None:need(same(snapshot,{'path':str(path),'expected_sha256':expected,'identity':value['identity'],'ancestors':a}),'read matches preflight identity')
def inventory_and_journals(pins,inventory,first,second):
    need(type(pins)is dict and 0<len(pins)<=16384 and type(inventory)is dict and set(inventory)==set(pins),'complete bounded inventory domain')
    total=0
    for p,d in pins.items():
        descriptor(ref(p,d));row=inventory[p];exact(row,'path expected_sha256 identity ancestors','inventory row')
        probe={'path':p,'expected_sha256':d,'observed_sha256':d,'bytes_observed':row['identity']['size'],'completed':True,'identity':row['identity'],'ancestors':row['ancestors'],'error':None}
        observation(probe,p,d,row);total+=row['identity']['size']
    need(total<=2*2**30,'complete recorded total cap')
    for raw in (first,second):
        lines=raw.splitlines(keepends=True);need(len(lines)==len(pins),'complete journal count')
        for line,(p,d)in zip(lines,sorted(pins.items())):
            row=strict(line);need(line==compact(row),'exact compact newline journal row');observation(row,p,d,inventory[p])
    return total

def current_base(read,mat,plan,historical):
    """Pinned V10 projection from V12; specialize its one recipe-schema check to V7."""
    migration_ref=mat['ref']('source_migration')
    need(migration_ref==ref(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0'),'fixed V12 current-plan source')
    raw=read.raw(migration_ref);tree=ast.parse(raw)
    selected=[node for node in tree.body if isinstance(node,ast.FunctionDef)and node.name=='v10_current_plan']
    need(len(selected)==1,'one exact frozen current-plan function')
    old_schema='persistent_string_promotion_v5_recovery_source_plan_v1'
    schema_nodes=[node for node in ast.walk(selected[0])if isinstance(node,ast.Constant)and node.value==old_schema]
    need(len(schema_nodes)==1,'exact one original V5 schema literal')
    comparisons=[node for node in ast.walk(selected[0])if isinstance(node,ast.Compare)and
                 isinstance(node.left,ast.Subscript)and isinstance(node.left.value,ast.Name)and node.left.value.id=='recipe'and
                 isinstance(node.left.slice,ast.Constant)and node.left.slice.value=='schema'and
                 len(node.ops)==1 and isinstance(node.ops[0],ast.Eq)and len(node.comparators)==1 and
                 node.comparators[0]is schema_nodes[0]]
    need(len(comparisons)==1,'exact recipe schema equality specialization')
    schema_nodes[0].value='persistent_string_promotion_v7_recovery_source_plan_v1'
    namespace={'require':need,'same_json':same}
    exec(compile(ast.fix_missing_locations(ast.Module(body=selected,type_ignores=[])),'<pinned V12 V10 projection with exact V7 schema>','exec',dont_inherit=True,optimize=0),namespace)
    recipe=read.doc(plan['current_recipe'])
    return namespace['v10_current_plan'](historical,plan,recipe)

def verify(read,w,post,mat,collection_ref,request_ref,reviewed_at):
    """Metadata-only replay of terminal/output contracts; never calls prepare/materialize/guard."""
    contract=read.doc(ref(*TERMINAL));command=read.doc(ref(*COMMAND));guard_template=read.doc(ref(*GUARD_COMMAND))
    request=read.doc(request_ref);w['validate_request'](request,WRITER[1]);need(request_ref['path']==str(w['REQUEST']),'fixed writer request')
    need(same(request['root_source_review'],ref(*WRITER_REVIEW)),'fixed writer root clearance')
    root_review=read.doc(ref(*WRITER_REVIEW));materializer_review=read.doc(ref(w['MATERIALIZER_REVIEW'],w['MATERIALIZER_REVIEW_SHA']))
    w['source_review'](root_review,{str(WRITER[0]):WRITER[1],str(w['MATERIALIZER']):w['MATERIALIZER_SHA'],str(w['MATERIALIZER_REVIEW']):w['MATERIALIZER_REVIEW_SHA']},'writer')
    w['source_review'](materializer_review,{str(w['MATERIALIZER']):w['MATERIALIZER_SHA']},'materializer')
    collection=read.doc(collection_ref);need(collection_ref['path']==str(COLLECTION),'fixed actual writer collection')
    need(collection['schema']==contract['collection_schema'],'writer collection schema')
    calls=[collection['start'],*collection['collections']];stdout=''.join(call['tool_result']['output']for call in calls)
    outcome_ref=ref(w['ATTEMPT']/'outcome.json',digest(stdout.encode()));outcome=read.doc(outcome_ref)
    need(read.raw(outcome_ref)==compact(outcome),'exact compact persisted writer outcome')
    argv=list(command['argv']);need(len(argv)==9 and argv[-1]is None and command['cwd']==str(ROOT),'fixed nine-argument writer template');argv[-1]=request_ref['sha256']
    adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
    post['validate_collection'](adapted,argv,outcome)
    exact(outcome,contract['successful_outcome_fields'],'complete writer outcome');need(outcome['schema']==contract['outcome_schema'],'writer outcome schema')
    need(same(outcome['root_request'],request_ref)and same(outcome['source_arguments'],[str(WRITER[0]),WRITER[1],request_ref['sha256']]),'outcome request/source arguments')
    for k in ('full_production_prepare_returned','full_production_materialize_returned','gate_written','fixed_outputs_complete','root_terminal_attestations_bound'):need(outcome[k]is True,'successful writer assertion '+k)
    for k in ('actual_boundary_tool_terminal_independently_verified_by_writer','history_rewritten','actual_guard_invoked','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(outcome[k]is False,'writer authority '+k)
    for k in ('error','traceback','failure_observation'):need(outcome[k]is None,'writer success without failure '+k)
    need(utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(reviewed_at),'writer/collection/review chronology')
    filenames={'source_arguments':'source-arguments.json','inventory':'input-inventory.json','declared_input_refs':'declared-input-refs.json','first-pass.jsonl':'first-pass.jsonl','second-pass.jsonl':'second-pass.jsonl','issuance':'issuance.json','materialization_result':'materialization-result.json','gate':None,'metadata_capture':'metadata-capture.json','checked_input_refs':'checked-input-refs.json'}
    files=outcome['files'];exact(files,contract['successful_file_keys'],'complete writer files');docs={}
    for k,name in filenames.items():
        need(descriptor(files[k])[0]==(w['GATE']if k=='gate'else w['ATTEMPT']/name),'fixed writer output '+k)
        docs[k]=read.raw(files[k])if k.endswith('.jsonl')else read.doc(files[k])
    capsule=read.doc(request['capsule']);report=read.doc(request['independent_boundary_review'])
    required=[ref(*WRITER),request['root_source_review'],ref(w['MATERIALIZER'],w['MATERIALIZER_SHA']),ref(w['MATERIALIZER_REVIEW'],w['MATERIALIZER_REVIEW_SHA'])]
    pins=w['derive_final_map'](capsule,request['capsule'],report,request['independent_boundary_review'],required)
    need(same(docs['declared_input_refs'],pins)and same(docs['checked_input_refs'],pins)and same(outcome['declared_input_refs'],files['declared_input_refs']),'complete identical final input maps')
    for p in (w['REQUEST'],w['GATE'],w['BOUNDARY_ACCEPTANCE'],w['ATTEMPT']/'issuance.json'):need(str(p)not in pins,'cycle-free final map')
    total=inventory_and_journals(pins,docs['inventory'],docs['first-pass.jsonl'],docs['second-pass.jsonl'])
    for k in ('captured_input_count','second_full_read_count','final_identity_check_count'):need(integer(outcome[k])==len(pins),'complete writer count '+k)
    need(integer(outcome['captured_input_bytes'])==total,'complete writer byte count')
    original=read.doc(capsule['original_preparation']);binding=read.doc(capsule['original_binding'])
    prep_acceptance=read.doc(request['preparation_root_acceptance']);boundary_acceptance=read.doc(request['boundary_root_acceptance'])
    w['validate_attestations'](request,capsule,original,prep_acceptance,boundary_acceptance)
    exact(original,w['PREPARATION_FIELDS'],'original preparation');exact(binding,mat['BINDING_KEYS'],'original binding')
    need(capsule['original_preparation']['path']==str(w['DEST']/'preparation-result.json'),'D9 original preparation')
    need(type(binding['input_refs'])is dict and all(pins.get(p)==d for p,d in binding['input_refs'].items()),'preserved original finite inputs')
    need(integer(prep_acceptance['input_count'])==len(binding['input_refs'])and integer(prep_acceptance['complete_input_count_with_history'])==len(original['complete_input_refs']),'accepted original counts')
    need(integer(prep_acceptance['input_bytes_per_pass'])==sum(docs['inventory'][p]['identity']['size']for p in binding['input_refs']),'accepted original byte census')
    w['request_chronology'](request,[root_review,materializer_review,capsule,report,binding,prep_acceptance,boundary_acceptance],outcome['started_utc'])
    history_raw=read.raw(original['history_ref']);need(original['history_ref']['path']==str(w['HISTORY'])and history_raw==encode(original['history']),'unchanged accepted D9 history bytes')
    need(pins.get(str(w['HISTORY']))==original['history_ref']['sha256'],'history in complete map')
    metadata_refs=[ref(*WRITER),request_ref,ref(*WRITER_REVIEW),ref(w['MATERIALIZER_REVIEW'],w['MATERIALIZER_REVIEW_SHA']),ref(w['MATERIALIZER'],w['MATERIALIZER_SHA']),request['capsule'],request['independent_boundary_review'],capsule['original_preparation'],capsule['original_binding'],request['preparation_root_acceptance'],request['boundary_root_acceptance']]
    metadata=docs['metadata_capture'];need(type(metadata)is list and len(metadata)==len(metadata_refs),'complete ordered bootstrap metadata journal')
    for observed,value in zip(metadata,metadata_refs):
        read.raw(value);observation(observed,value['path'],value['sha256'],docs['inventory'].get(value['path']))
    source_args=docs['source_arguments'];exact(source_args,'argv source bootstrap_source_observation proof_acceptance full_port_complete','source arguments')
    need(same(source_args['argv'],outcome['source_arguments'])and same(source_args['source'],ref(*WRITER)),'persisted source args');w['no_proof'](source_args)
    observation(source_args['bootstrap_source_observation'],*WRITER)
    need(same(source_args['bootstrap_source_observation']['identity'],metadata[0]['identity']),'same source file before attempt directory creation')
    issuance=docs['issuance'];exact(issuance,'schema issuer issued_utc one_shot serial_slot_assigned fresh_root_absence independent_boundary_review proof_acceptance full_port_complete','late issuance')
    expected_issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':issuance['issued_utc'],'one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':capsule['final_absence'],'independent_boundary_review':request['independent_boundary_review'],**FALSE}
    need(same(issuance,expected_issuance)and utc(outcome['started_utc'])<=utc(issuance['issued_utc'])<=utc(outcome['finished_utc']),'exact bounded issuance')
    need(0<=(utc(reviewed_at)-utc(issuance['issued_utc'])).total_seconds()<=120,'existing gate freshness; never reset issuance')
    plan=read.doc(mat['ref']('plan'));historical=read.doc(plan['base_plan']);base=current_base(read,mat,plan,historical)
    for value in (mat['ref']('plan'),plan['base_plan'],plan['current_recipe'],mat['ref']('source_migration')):need(pins.get(value['path'])==value['sha256'],'gate plan in closed map')
    expected_gate={'schema':'persistent_string_promotion_root_recovery_one_shot_schedule_v7','issuer':'root','issued_utc':issuance['issued_utc'],'one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'all_command_receipts_listed':True,'plan':mat['ref']('plan'),'base_plan':plan['base_plan'],'guard':mat['ref']('guard'),'launcher':mat['ref']('outer'),'recipe_sha256':base['recipe']['sha256'],'expected_request_sha256':base['expected_request_sha256'],'concrete_recipe':base['concrete_recipe'],'command_argv':base['command_argv'],'resource_contract':base['resource_contract'],'destinations':plan['destinations'],'source_root_review':mat['ref']('source_root'),'source_peer_review':mat['ref']('source_peer'),'input_refs':pins,'auditor_bundle':binding['auditor_bundle'],'post_disposition_history':original['history_ref'],'fresh_root_absence':issuance['fresh_root_absence'],'independent_boundary_review':issuance['independent_boundary_review'],**FALSE}
    gate=docs['gate'];need(len(expected_gate)==26 and same(gate,expected_gate)and read.raw(files['gate'])==encode(gate),'exact 26-field source-derived gate bytes')
    materialized=docs['materialization_result'];expected_boundary={'gate':files['gate'],'issued_utc':issuance['issued_utc'],'intervening_sessions':original['post_disposition_sessions'],'leaders':original['leaders'],'required_absent_pids':original['required_absent_pids'],'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,'auditor_root_disposition':binding['auditor_bundle']['root_disposition'],'root_assertion_scope':'Explicit complete finite serial history and one-shot root slot; no proof or reusable-origin acceptance.',**FALSE}
    expected_result={'schema':'persistent_string_promotion_v8_materialized_boundary_v1','gate':gate,'gate_ref':files['gate'],'history':original['history'],'history_ref':original['history_ref'],'checked_boundary':expected_boundary,'guard_source':mat['ref']('guard'),'guard_arguments':[str(w['GATE']),files['gate']['sha256']],'root_reviewed_exact_buffer_dispatch_still_required':True,'actual_guard_invoked':False,'physical_identity_or_current_absence_observed':False,'compiler_launch_authorized':False,**FALSE}
    need(len(expected_result)==14 and same(materialized,expected_result),'exact full materialization result and checked boundary')
    guard_argv=list(guard_template['argv']);need(len(guard_argv)==9 and guard_argv[-1]is None and guard_template['cwd']==str(ROOT),'reviewed nine-argument guard template')
    need(same(guard_template['guard'],materialized['guard_source'])and same(guard_argv[7:],[str(w['GATE']),None]),'exact guard route and gate argument');guard_argv[-1]=files['gate']['sha256']
    return {'outcome':outcome_ref,'collection':collection_ref,'root_request':request_ref,'gate':files['gate'],'issuance':files['issuance'],'materialization_result':files['materialization_result'],'history':original['history_ref'],'input_count':len(pins),'input_bytes_per_pass':total,'actual_tool_session':collection['session_id'],'gate_issued_utc':issuance['issued_utc'],'guard_argv':guard_argv}

def write_exclusive(path,raw):
    with path.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return ref(path,digest(raw))
def absent(path):
    try:path.lstat()
    except FileNotFoundError:return
    raise ValueError('exclusive output already exists: '+str(path))
def main():
    need(len(sys.argv)==4,'helper source SHA, actual writer collection SHA, actual writer request SHA required')
    self_sha,collection_sha,request_sha=map(sha,sys.argv[1:]);read=Metadata();read.raw(ref(SELF,self_sha))
    w=module(read.raw(ref(*WRITER)),WRITER[0]);post=module(read.raw(ref(*POST)),POST[0]);mat=module(read.raw(ref(w['MATERIALIZER'],w['MATERIALIZER_SHA'])),w['MATERIALIZER'])
    verified=verify(read,w,post,mat,ref(COLLECTION,collection_sha),ref(w['REQUEST'],request_sha),now());read.finish()
    need(0<=(utc(now())-utc(verified['gate_issued_utc'])).total_seconds()<=120,'gate still fresh at acceptance')
    absent(OUT);absent(ACCEPTANCE);OUT.mkdir(exist_ok=False)
    guard_request={'cmd':shlex.join(verified.pop('guard_argv')),'workdir':str(ROOT),'yield_time_ms':1000,'max_output_tokens':6000}
    guard_ref=write_exclusive(OUT/'guard-command-request.json',encode(guard_request))
    acceptance={'schema':'persistent_string_promotion_gate_materialization_root_actual_acceptance_v1','issuer':'root','recorded_utc':now(),'source':ref(SELF,self_sha),'checked_files':dict(read.checked),**verified,'guard_command_request':guard_ref,'actual_tool_terminal_collected':True,'actual_tool_terminal_exit_code':0,'exact_reviewed_dispatch_and_full_collection_verified':True,'both_complete_input_pass_journals_verified':True,'all_materialized_outputs_and_unchanged_history_verified':True,'actual_gate_materialization_accepted':True,'independent_physical_payload_reread_performed':False,'current_process_absence_observed':False,'ordinary_proof_or_audit_command_job_created':False,'actual_guard_invoked':False,'compiler_launch_authorized':False,**FALSE}
    accepted_ref=write_exclusive(ACCEPTANCE,encode(acceptance))
    print(compact({'root_actual_writer_acceptance':accepted_ref,'guard_command_request':guard_ref,'actual_guard_invoked':False,'compiler_launch_authorized':False,**FALSE}).decode(),end='');return 0
if __name__=='__main__':raise SystemExit(main())
