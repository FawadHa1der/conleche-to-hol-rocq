"""Root-authorized finite gate materialization; never dispatches a compiler."""
import datetime,hashlib,json,math,os,re,stat,sys,traceback
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
SELF=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v5/materialize.py')
ATTEMPT=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-v8')
REQUEST=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-gate-materialization-root-request-v8.json')
ROOT_REVIEW=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-gate-materialization-root-source-review-v5.json')
CAPSULE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-boundary-review-root-capsule-v8.json')
REPORT=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json')
PREPARATION_ACCEPTANCE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json')
BOUNDARY_ACCEPTANCE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json')
BOUNDARY_COLLECTION=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-root-launch-v8/tool-terminal-collection.json')
DEST=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v7')
HISTORY=DEST/'post-disposition-history.json';GATE=DEST/'root-one-shot-gate.json'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MAX_FILES=16384;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30
IDENTITY_KEYS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
MATERIALIZER=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py');MATERIALIZER_SHA='428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'
MATERIALIZER_REVIEW=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-builder-root-source-review-v7.json');MATERIALIZER_REVIEW_SHA='054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0'
def need(value,message):
    if not value:raise ValueError(message)

def exact(value,fields,label):need(type(value)is dict and set(value)==set(fields.split()),label+' fields')

def ref(p,d):return {'path':str(p),'sha256':d}

def digest(raw):return hashlib.sha256(raw).hexdigest()

def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()

def envelope(value):return (json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()

def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()

def utc_time(value):
    need(type(value)is str,'UTC timestamp text');result=datetime.datetime.fromisoformat(value)
    need(result.utcoffset()==datetime.timedelta(0),'UTC timestamp offset');return result

def strict_json(raw):
    def pairs(items):
        result={}
        for key,value in items:need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def reject(value):raise ValueError('nonfinite JSON constant')
    def floating(value):
        result=float(value);need(math.isfinite(result),'nonfinite JSON float');return result
    return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)

def descriptor(value):
    exact(value,'path sha256','descriptor');p=value['path'];d=value['sha256']
    need(type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p
         and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical explicit path')
    need(type(d)is str and re.fullmatch('[0-9a-f]{64}',d)is not None,'full SHA256')
    return Path(p),d

def identity(s):return {k:getattr(s,'st_'+k)for k in IDENTITY_KEYS}

def ancestors(p):
    result={}
    for a in reversed(p.parents):
        s=a.lstat();need(stat.S_ISDIR(s.st_mode)and a.resolve(strict=True)==a,'canonical real ancestor')
        result[str(a)]={k:getattr(s,'st_'+k)for k in ('mode','dev','ino','nlink')}
    return result

def inspect_leaf(p,expected):
    p,d=descriptor(ref(p,expected));parents=ancestors(p);s=p.lstat()
    need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p,'canonical single-link regular leaf')
    need(0<=s.st_size<=MAX_LEAF,'256MiB per-leaf cap before content access')
    return {'path':str(p),'expected_sha256':d,'identity':identity(s),'ancestors':parents}

def check_identity(p,snapshot):
    need(inspect_leaf(p,snapshot['expected_sha256'])==snapshot,'leaf or ancestor identity changed: '+str(p))

class CaptureFailure(ValueError):
    def __init__(self,error,observation):
        super().__init__(str(error));self.observation=observation

def read_leaf(p,expected,retain,snapshot=None):
    report={'path':str(p),'expected_sha256':expected,'bytes_observed':0,'observed_sha256':None,'completed':False,'identity':None,'ancestors':None,'error':None}
    chunks=[];h=hashlib.sha256();fd=None
    try:
        current=inspect_leaf(p,expected)
        need(snapshot is None or current==snapshot,'pre-open identity differs from captured inventory')
        report.update(identity=current['identity'],ancestors=current['ancestors'])
        fd=os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
        need(identity(os.fstat(fd))==current['identity'],'opened identity differs')
        remaining=current['identity']['size']
        while remaining:
            block=os.read(fd,min(1048576,remaining));need(bool(block),'short complete leaf read')
            remaining-=len(block);report['bytes_observed']+=len(block);h.update(block)
            if retain:chunks.append(block)
        need(identity(os.fstat(fd))==current['identity'],'opened identity changed during full read')
        os.close(fd);fd=None;check_identity(p,current)
        report['observed_sha256']=h.hexdigest()
        need(report['observed_sha256']==expected,'full leaf hash differs')
        report['completed']=True
        return (b''.join(chunks)if retain else None),report,current
    except BaseException as error:
        report.update(observed_sha256=h.hexdigest(),error={'type':type(error).__name__,'message':str(error)})
        raise CaptureFailure(error,report)from error
    finally:
        if fd is not None:os.close(fd)

def write_bytes(p,raw):
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return ref(p,digest(raw))

def save(p,value):return write_bytes(p,encode(value))

def journal(stream,value):stream.write(envelope(value));stream.flush();os.fsync(stream.fileno())

def absent(p):
    try:p.lstat()
    except FileNotFoundError:return
    raise ValueError('occupied fixed output generation: '+str(p))

def source_review(value,pins,label):
    need(value['issuer']=='root'and value['source_review_passed']is True and value['blocking_findings']==[],label+' root source clearance')
    need(value['proof_acceptance']is False and value['full_port_complete']is False,label+' no proof authority')
    need(type(value['checked_files'])is dict and all(value['checked_files'].get(p)==d for p,d in pins.items()),label+' exact source pins')

"""Draft additions for the finite root-authorized gate writer. Source only."""

REQUEST_FIELDS='schema issuer issued_utc source root_source_review capsule independent_boundary_review preparation_root_acceptance boundary_root_acceptance one_shot serial_slot_assigned no_intervening_command_jobs late_gate_utc_after_capture_authorized proof_acceptance full_port_complete'
CAPSULE_FIELDS='schema issuer recorded_utc source root_source_review input_refs original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence all_relevant_controls_listed no_intervening_command_jobs actual_review_authorized proof_acceptance full_port_complete'
BOUNDARY_ACCEPTANCE_FIELDS='schema issuer recorded_utc capsule independent_boundary_review tool_terminal_collection actual_tool_terminal_reviewed actual_boundary_terminal_accepted proof_acceptance full_port_complete'
PREPARATION_ACCEPTANCE_FIELDS='schema issuer recorded_utc checked_files preparation_result history tool_terminal_collection actual_tool_session actual_tool_terminal_collected actual_tool_terminal_exit_code actual_full_preparation_accepted exact_reviewed_dispatch_and_full_collection_verified both_complete_input_pass_journals_verified input_count input_bytes_per_pass complete_input_count_with_history independent_actual_boundary_review_accepted independent_physical_reread_performed_by_root_metadata_helper current_process_absence_observed ordinary_proof_or_audit_command_job_created gate_issued compiler_launch_authorized proof_acceptance full_port_complete'
PREPARATION_FIELDS='schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'
BOUNDARY_FIELDS='schema reviewer scope recorded_utc checked_files historical_baseline root_auditor_disposition post_disposition_history final_root_absence all_jobs_since_disposition_listed all_command_receipts_listed complete_leader_and_control_union_verified raw_absence_reparsed failed_generations_preserved_and_unusable actual_boundary_review_passed blocking_findings compiler_launch_authorized proof_acceptance full_port_complete'

def no_proof(value):
    need(value['proof_acceptance']is False and value['full_port_complete']is False,'no proof acceptance or completion authority')

def map_ref(pins,value):
    p,d=descriptor(value);need(pins.get(str(p))==d,'required exact finite input pin: '+str(p));return p,d

def canonical_input(p,d):
    descriptor(ref(p,d))
    need(p.startswith(str(ROOT)+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p==PYTHON and d==PYTHON_SHA),'canonical finite input domain; no Python alias')

def derive_final_map(capsule,capsule_ref,report,report_ref,required):
    exact(capsule,CAPSULE_FIELDS,'root final boundary capsule');no_proof(capsule)
    need(capsule['schema']=='persistent_string_promotion_final_boundary_review_capsule_v1'and capsule['issuer']=='root','root capsule schema')
    for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized'):need(capsule[k]is True,'root capsule assertion '+k)
    pins=capsule['input_refs'];need(type(pins)is dict and 0<len(pins)<=MAX_FILES-2,'finite capsule input map')
    for p,d in pins.items():canonical_input(p,d)
    for k in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):map_ref(pins,capsule[k])
    for value in required:map_ref(pins,value)
    cp,cd=descriptor(capsule_ref);rp,rd=descriptor(report_ref)
    need(str(cp)==str(CAPSULE)and str(rp)==str(REPORT)and str(cp)not in pins and str(rp)not in pins,'cycle-free fixed capsule and report')
    exact(report,BOUNDARY_FIELDS,'complete independent boundary report');no_proof(report)
    need(report['compiler_launch_authorized']is False and report['actual_boundary_review_passed']is True and report['blocking_findings']==[],'independent actual boundary review passed without proof authority')
    need(report['checked_files']=={**pins,str(cp):cd},'exact peer checked map adds capsule only')
    need(report['final_root_absence']==capsule['final_absence'],'same reviewed final absence')
    return {**pins,str(cp):cd,str(rp):rd}

def validate_request(request,source_sha):
    exact(request,REQUEST_FIELDS,'root gate materialization request');no_proof(request)
    need(request['schema']=='persistent_string_promotion_gate_materialization_root_request_v1'and request['issuer']=='root','root gate materialization request schema')
    need(request['source']==ref(SELF,source_sha),'exact writer source')
    for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):need(request[k]is True,'root gate request assertion '+k)
    for k,p in [('root_source_review',ROOT_REVIEW),('capsule',CAPSULE),('independent_boundary_review',REPORT),('preparation_root_acceptance',PREPARATION_ACCEPTANCE),('boundary_root_acceptance',BOUNDARY_ACCEPTANCE)]:need(descriptor(request[k])[0]==p,'fixed root request anchor '+k)

def validate_attestations(request,capsule,prepared,prep_acceptance,boundary_acceptance):
    exact(prep_acceptance,PREPARATION_ACCEPTANCE_FIELDS,'root actual preparation acceptance');no_proof(prep_acceptance)
    need(prep_acceptance['schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and prep_acceptance['issuer']=='root','V9 preparation root acceptance')
    for k in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):need(prep_acceptance[k]is True,'root preparation attestation '+k)
    need(type(prep_acceptance['actual_tool_terminal_exit_code'])is int and prep_acceptance['actual_tool_terminal_exit_code']==0,'root accepted preparation exit zero')
    session=prep_acceptance['actual_tool_session'];need(session is None or(type(session)is int and session>0),'root actual preparation synchronous or positive primitive session')
    for k in ('independent_actual_boundary_review_accepted','independent_physical_reread_performed_by_root_metadata_helper','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','gate_issued','compiler_launch_authorized'):need(prep_acceptance[k]is False,'root preparation scope '+k)
    need(prep_acceptance['preparation_result']==capsule['original_preparation']and prep_acceptance['history']==prepared['history_ref']and prep_acceptance['tool_terminal_collection']==capsule['preparation_collection'],'root preparation result/history/collection links')
    need(type(prep_acceptance['checked_files'])is dict,'root detailed preparation evidence map')
    for value in (prep_acceptance['preparation_result'],prep_acceptance['history'],prep_acceptance['tool_terminal_collection']):map_ref(prep_acceptance['checked_files'],value)
    exact(boundary_acceptance,BOUNDARY_ACCEPTANCE_FIELDS,'root actual boundary terminal acceptance');no_proof(boundary_acceptance)
    need(boundary_acceptance['schema']=='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1'and boundary_acceptance['issuer']=='root','root boundary terminal attestation schema')
    need(boundary_acceptance['capsule']==request['capsule']and boundary_acceptance['independent_boundary_review']==request['independent_boundary_review'],'root accepted exact capsule and report')
    need(descriptor(boundary_acceptance['tool_terminal_collection'])[0]==BOUNDARY_COLLECTION,'fixed independently reviewed boundary collection')
    need(boundary_acceptance['actual_tool_terminal_reviewed']is True and boundary_acceptance['actual_boundary_terminal_accepted']is True,'root actual boundary terminal acceptance')

def request_chronology(request,records,started):
    issued=utc_time(request['issued_utc'])
    need(max(utc_time(r['recorded_utc'])for r in records)<=issued<=utc_time(started),'request must follow bound provenance and precede actual writer start')

def preflight(pins):
    need(type(pins)is dict and 0<len(pins)<=MAX_FILES,'finite16384 input map')
    inventory={};total=0
    for p,d in sorted(pins.items()):
        canonical_input(p,d);row=inspect_leaf(Path(p),d);inventory[p]=row;total+=row['identity']['size']
        need(total<=MAX_TOTAL,'2GiB total cap before selected input passes')
    return inventory,total

def load_materializer(source):
    need(digest(source)==MATERIALIZER_SHA,'exact reviewed V4 source buffer')
    module={'__name__':'_exact_checked_gate_materializer','__file__':str(MATERIALIZER)}
    exec(compile(source,str(MATERIALIZER),'exec',dont_inherit=True,optimize=0),module)
    need(module['OUTPUT']==str(DEST)and module['HISTORY_PATH']==str(HISTORY)and module['GATE_PATH']==str(GATE),'fixed V9 output generation')
    return module

def compare_prepared(result,original,pins,buffers):
    exact(result,PREPARATION_FIELDS,'complete production preparation result');exact(original,PREPARATION_FIELDS,'root accepted original preparation')
    need(result['schema']=='persistent_string_promotion_v8_boundary_preparation_v1','unchanged production preparation schema')
    for k in PREPARATION_FIELDS.split():
        if k!='complete_input_refs':need(encode(result[k])==encode(original[k]),'expanded preparation changes original field '+k)
    need(result['complete_input_refs']==pins,'expanded preparation exact complete map')
    for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(result[k]is False,'pure preparation authority '+k)
    raw=encode(result['history']);need(result['history_ref']==ref(HISTORY,digest(raw))and buffers[str(HISTORY)]==raw,'existing history exact bytes; never rewrite')

COMPACT_METADATA_ROOT = ATTEMPT
COMPACT_METADATA_ARGUMENTS = frozenset(('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-v8/input-inventory.json', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-v8/declared-input-refs.json', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-v8/checked-input-refs.json'))

def compact_metadata_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'),
                       allow_nan=False) + '\n').encode()

def save_compact_metadata(path, value):
    need((type(path) is str or isinstance(path, Path)) and
         str(path) in COMPACT_METADATA_ARGUMENTS,
         'only exact allowlisted fresh compact metadata arguments')
    path = COMPACT_METADATA_ROOT / path
    raw = compact_metadata_bytes(value)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return ref(path, hashlib.sha256(raw).hexdigest())

def main():
    owned=False;code=1;metadata=[];files={};logs=[];checked={};failure=None
    outcome={'schema':'persistent_string_promotion_gate_materialization_outcome_v1','started_utc':utc(),'finished_utc':None,'source_arguments':list(sys.argv),'root_request':None,'declared_input_refs':None,'captured_input_count':0,'captured_input_bytes':0,'second_full_read_count':0,'final_identity_check_count':0,'full_production_prepare_returned':False,'full_production_materialize_returned':False,'gate_written':False,'fixed_outputs_complete':False,'files':files,'error':None,'traceback':None,'failure_observation':None,'root_terminal_attestations_bound':False,'actual_boundary_tool_terminal_independently_verified_by_writer':False,'history_rewritten':False,'actual_guard_invoked':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    try:
        need(len(sys.argv)==3,'source SHA and root request SHA required');source_sha,request_sha=sys.argv[1:]
        _,observation,_=read_leaf(SELF,source_sha,False)
        ATTEMPT.mkdir(exist_ok=False);owned=True
        files['source_arguments']=save(ATTEMPT/'source-arguments.json',{'argv':list(sys.argv),'source':ref(SELF,source_sha),'bootstrap_source_observation':observation,'proof_acceptance':False,'full_port_complete':False})
        def meta(value):
            p,d=descriptor(value);s=inspect_leaf(p,d);need(s['identity']['size']<=16*2**20,'bounded source/metadata bootstrap')
            raw,observed,_=read_leaf(p,d,True,s);metadata.append(observed);return raw
        def doc(value):return strict_json(meta(value))
        meta(ref(SELF,source_sha));request=doc(ref(REQUEST,request_sha));validate_request(request,source_sha);outcome['root_request']=ref(REQUEST,request_sha)
        root_review=doc(request['root_source_review']);source_review(root_review,{str(SELF):source_sha,str(MATERIALIZER):MATERIALIZER_SHA,str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA},'gate writer')
        materializer_review=doc(ref(MATERIALIZER_REVIEW,MATERIALIZER_REVIEW_SHA));source_review(materializer_review,{str(MATERIALIZER):MATERIALIZER_SHA},'V4 materializer')
        source=meta(ref(MATERIALIZER,MATERIALIZER_SHA));capsule=doc(request['capsule']);report=doc(request['independent_boundary_review'])
        pins=derive_final_map(capsule,request['capsule'],report,request['independent_boundary_review'],[ref(SELF,source_sha),request['root_source_review'],ref(MATERIALIZER,MATERIALIZER_SHA),ref(MATERIALIZER_REVIEW,MATERIALIZER_REVIEW_SHA)])
        for p in (REQUEST,GATE,BOUNDARY_ACCEPTANCE,ATTEMPT/'issuance.json'):need(str(p)not in pins,'future request/issuance/gate/terminal acceptance must remain outside closed map')
        original=doc(capsule['original_preparation']);binding=doc(capsule['original_binding'])
        need(capsule['original_preparation']['path']==str(DEST/'preparation-result.json'),'V9 original preparation path')
        prep_acceptance=doc(request['preparation_root_acceptance']);boundary_acceptance=doc(request['boundary_root_acceptance'])
        validate_attestations(request,capsule,original,prep_acceptance,boundary_acceptance)
        need(type(binding['input_refs'])is dict and all(pins.get(p)==d for p,d in binding['input_refs'].items()),'original finite input pins preserved')
        need(type(prep_acceptance['input_count'])is int and prep_acceptance['input_count']==len(binding['input_refs'])and type(prep_acceptance['complete_input_count_with_history'])is int and prep_acceptance['complete_input_count_with_history']==len(original['complete_input_refs']),'root preparation declared counts')
        request_chronology(request,[root_review,materializer_review,capsule,report,binding,prep_acceptance,boundary_acceptance],outcome['started_utc']);outcome['root_terminal_attestations_bound']=True
        absent(GATE);inventory,total=preflight(pins);files['inventory']=save_compact_metadata(ATTEMPT/'input-inventory.json',inventory)
        files['declared_input_refs']=save_compact_metadata(ATTEMPT/'declared-input-refs.json',pins);outcome['declared_input_refs']=files['declared_input_refs'];buffers={}
        with(ATTEMPT/'first-pass.jsonl').open('xb')as log:
            logs.append(ATTEMPT/'first-pass.jsonl')
            for p,d in sorted(pins.items()):
                try:raw,observed,_=read_leaf(Path(p),d,True,inventory[p])
                except CaptureFailure as error:journal(log,error.observation);raise
                journal(log,observed);buffers[p]=raw;checked[p]=d;outcome['captured_input_count']+=1;outcome['captured_input_bytes']+=len(raw)
        need(outcome['captured_input_bytes']==total,'complete first pass bytes')
        need(type(prep_acceptance['input_bytes_per_pass'])is int and prep_acceptance['input_bytes_per_pass']==sum(len(buffers[p])for p in binding['input_refs']),'root preparation original byte census')
        expanded=dict(binding);expanded['input_refs']=pins;module=load_materializer(source)
        returned=module['prepare'](expanded,buffers);need(type(returned)is tuple and len(returned)==7,'full production prepare seven-value return')
        compare_prepared(returned[0],original,pins,buffers);outcome['full_production_prepare_returned']=True
        with(ATTEMPT/'second-pass.jsonl').open('xb')as log:
            logs.append(ATTEMPT/'second-pass.jsonl')
            for p,d in sorted(pins.items()):
                try:_,observed,_=read_leaf(Path(p),d,False,inventory[p])
                except CaptureFailure as error:journal(log,error.observation);raise
                journal(log,observed);outcome['second_full_read_count']+=1
        for p,snapshot in inventory.items():check_identity(Path(p),snapshot);outcome['final_identity_check_count']+=1
        for observed in metadata:check_identity(Path(observed['path']),{'path':observed['path'],'expected_sha256':observed['expected_sha256'],'identity':observed['identity'],'ancestors':observed['ancestors']})
        need(outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==len(pins),'complete physical passes and final identity census')
        issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':utc(),'one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':capsule['final_absence'],'independent_boundary_review':request['independent_boundary_review'],'proof_acceptance':False,'full_port_complete':False}
        files['issuance']=save(ATTEMPT/'issuance.json',issuance)
        materialized=module['materialize'](expanded,buffers,issuance);outcome['full_production_materialize_returned']=True
        need(materialized['history']==original['history']and materialized['history_ref']==original['history_ref']and encode(materialized['history'])==buffers[str(HISTORY)],'materialization preserves existing history')
        gate=materialized['gate'];need(type(gate)is dict and len(gate)==26 and gate['input_refs']==pins and gate['issued_utc']==issuance['issued_utc'],'exact materialized gate map and issuance')
        no_proof(gate);raw=encode(gate);need(materialized['gate_ref']==ref(GATE,digest(raw))and materialized['guard_arguments']==[str(GATE),digest(raw)],'materialized gate descriptor and dispatch arguments')
        files['materialization_result']=save(ATTEMPT/'materialization-result.json',materialized)
        for p,snapshot in inventory.items():check_identity(Path(p),snapshot)
        for observed in metadata:check_identity(Path(observed['path']),{'path':observed['path'],'expected_sha256':observed['expected_sha256'],'identity':observed['identity'],'ancestors':observed['ancestors']})
        absent(GATE);files['gate']=write_bytes(GATE,raw);outcome['gate_written']=True;outcome['fixed_outputs_complete']=True;code=0
    except BaseException as error:
        if isinstance(error,CaptureFailure):failure=error.observation
        outcome.update(error={'type':type(error).__name__,'message':str(error)},traceback=traceback.format_exc())
    outcome.update(finished_utc=utc(),failure_observation=failure)
    if owned:
        try:
            for p in logs:files[p.name]=ref(p,digest(p.read_bytes()))
            files['metadata_capture']=save(ATTEMPT/'metadata-capture.json',metadata);files['checked_input_refs']=save_compact_metadata(ATTEMPT/'checked-input-refs.json',checked)
            write_bytes(ATTEMPT/'outcome.json',envelope(outcome))
        except BaseException as error:
            outcome.update(fixed_outputs_complete=False,persistence_error={'type':type(error).__name__,'message':str(error)},persistence_traceback=traceback.format_exc());code=1
    print(envelope(outcome).decode(),end='');return code

if __name__=='__main__':raise SystemExit(main())
