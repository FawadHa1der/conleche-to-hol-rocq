"""Finite physical capture and exact full pure preparation; no gate or dispatch."""
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
import traceback

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
SELF = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v10/prepare.py')
ATTEMPT = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v11')
DEST = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v10')
REQUEST = Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-disposition-v11.json')
RUNNER_REVIEW = Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-source-review-v10.json')
BINDING = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/boundary-bindings.draft.json')
BINDING_SHA = '77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011'
MATERIALIZER = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py')
MATERIALIZER_SHA = '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'
MATERIALIZER_REVIEW = Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-builder-root-source-review-v8.json')
MATERIALIZER_REVIEW_SHA = 'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MAX_FILES = 16384;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30
EXPECTED_FILES = 15721;EXPECTED_BYTES = 1879160269
IDENTITY_KEYS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
BINDING_FIELDS='schema issuer recorded_utc input_refs auditor_bundle post_disposition_jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids preservation_session verification_session preservation_manifest verification_result parts_manifest archive_representation proof_acceptance full_port_complete'
PREPARATION_FIELDS='schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete historical_representation'
REQUEST_FIELDS='schema issuer issued_utc source binding materializer materializer_root_source_review runner_root_source_review proof_acceptance full_port_complete'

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
def request_chronology(request,binding,runner_review,materializer_review,started):
    issued=utc_time(request['issued_utc'])
    need(max(utc_time(record['recorded_utc'])for record in (binding,runner_review,materializer_review))<=issued<=utc_time(started),
         'request chronology must follow bound clearances/binding and precede actual runner start')

def preflight(pins):
    need(type(pins)is dict and len(pins)==EXPECTED_FILES and len(pins)<=MAX_FILES,'exact finite2808 input map within8192 cap')
    inventory={};total=0
    for p,d in sorted(pins.items()):
        descriptor(ref(p,d))
        need(p.startswith(str(ROOT)+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p==PYTHON and d==PYTHON_SHA),'canonical actual input domain; no Python alias')
        try:row=inspect_leaf(Path(p),d)
        except BaseException as error:raise ValueError('input preflight '+p+': '+str(error))from error
        inventory[p]=row;total+=row['identity']['size']
        need(total<=MAX_TOTAL,'2GiB total cap before input content access')
    need(total==EXPECTED_BYTES,'exact selected input byte census')
    return inventory,total

def full_prepare(source,binding,buffers):
    need(digest(source)==MATERIALIZER_SHA,'exact reviewed V3 source buffer')
    module={'__name__':'_exact_checked_boundary_prepare','__file__':str(MATERIALIZER)}
    exec(compile(source,str(MATERIALIZER),'exec',dont_inherit=True,optimize=0),module)
    returned=module['prepare'](binding,buffers)
    need(type(returned)is tuple and len(returned)==7,'complete production prepare return')
    result=returned[0];exact(result,PREPARATION_FIELDS,'production preparation result')
    need(result['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','production preparation schema')
    for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        need(result[k]is False,'preparation result authority '+k)
    history_raw=encode(result['history']);result_raw=encode(result)
    history_ref=ref(DEST/'post-disposition-history.json',digest(history_raw))
    need(result['history_ref']==history_ref,'exact production history reference')
    original=binding['input_refs'];complete=result['complete_input_refs']
    need(type(complete)is dict and complete=={**original,history_ref['path']:history_ref['sha256']},'production complete input map unchanged except exact returned history')
    memory=returned[1]
    need(type(memory.pins)is dict and memory.pins==complete and type(memory.buffers)is dict and set(memory.buffers)==set(complete),'complete returned preparation memory')
    need(all(memory.buffers[p]is raw for p,raw in buffers.items())and memory.buffers[history_ref['path']]==history_raw,'returned memory preserves captured bytes and exact generated history')
    summary,policy_raw=historical_summary_api(memory.pins,memory.buffers)
    summary['validate_summary'](result['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=memory.pins,physical_sizes=historical_summary_sizes(memory.pins,memory.buffers))
    return result,history_raw,result_raw

COMPACT_METADATA_ROOT = ATTEMPT
COMPACT_METADATA_ARGUMENTS = frozenset(('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v11/input-inventory.json', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v11/declared-input-refs.json', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v11/checked-input-refs.json'))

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

HISTORICAL_SUMMARY_SOURCE = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py', 'sha256': '016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'}
HISTORICAL_SUMMARY_POLICY = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json', 'sha256': 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}

def historical_summary_api(pins,buffers):
    need(type(pins)is dict and type(buffers)is dict and set(pins)==set(buffers),'complete summary physical buffers')
    retained={}
    for value in (HISTORICAL_SUMMARY_SOURCE,HISTORICAL_SUMMARY_POLICY):
        need(type(value)is dict and set(value)=={'path','sha256'},'exact summary implementation descriptor')
        path,digest=value['path'],value['sha256']
        need(pins.get(path)==digest,'summary implementation is a physical pin')
        raw=buffers[path]
        need(type(raw)is bytes and len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==digest,'exact bounded retained summary implementation')
        retained[path]=raw
    path=HISTORICAL_SUMMARY_SOURCE['path']
    namespace={'__name__':'_exact_retained_historical_summary_contract','__file__':path}
    exec(compile(retained[path],path,'exec',dont_inherit=True,optimize=0),namespace)
    need(namespace['POLICY_SHA256']==HISTORICAL_SUMMARY_POLICY['sha256'],'summary fixed policy binding')
    return namespace,retained[HISTORICAL_SUMMARY_POLICY['path']]

def historical_summary_sizes(pins,buffers):
    need(type(pins)is dict and type(buffers)is dict and set(pins)<=set(buffers),'complete authenticated summary size subset')
    need(all(type(buffers[path])is bytes for path in pins),'immutable authenticated summary buffers')
    return {path:len(buffers[path])for path in pins}

def main():
    owned=False;code=1;metadata=[];files={};failure_observation=None;checked_inputs={};created_logs=[]
    outcome={'schema':'persistent_string_promotion_boundary_preparation_outcome_v1','started_utc':utc(),'finished_utc':None,
      'source_arguments':list(sys.argv),'root_request':None,'declared_input_refs':None,'captured_input_count':0,'captured_input_bytes':0,
      'second_full_read_count':0,'final_identity_check_count':0,'full_production_prepare_returned':False,'fixed_outputs_complete':False,
      'files':files,'error':None,'traceback':None,'failure_observation':None,'gate_issued':False,'compiler_launch_authorized':False,
      'proof_acceptance':False,'full_port_complete':False}
    try:
        need(len(sys.argv)==3,'source SHA and root request SHA required');source_sha,request_sha=sys.argv[1:]
        _,observation,_=read_leaf(SELF,source_sha,False)
        ATTEMPT.mkdir(exist_ok=False);owned=True
        files['source_arguments']=save(ATTEMPT/'source-arguments.json',{'argv':list(sys.argv),'source':ref(SELF,source_sha),'bootstrap_source_observation':observation,'proof_acceptance':False,'full_port_complete':False})
        def metadata_read(value):
            p,d=descriptor(value);raw,observed,_=read_leaf(p,d,True);metadata.append(observed);return raw
        metadata_read(ref(SELF,source_sha))
        request_raw=metadata_read(ref(REQUEST,request_sha));request=strict_json(request_raw);exact(request,REQUEST_FIELDS,'root preparation request')
        need(request['schema']=='persistent_string_promotion_boundary_preparation_root_disposition_v1'and request['issuer']=='root','root preparation request schema')
        need(request['proof_acceptance']is False and request['full_port_complete']is False,'no proof authority')
        need(request['source']==ref(SELF,source_sha)and request['binding']==ref(BINDING,BINDING_SHA)and request['materializer']==ref(MATERIALIZER,MATERIALIZER_SHA),'fixed source binding and materializer descriptors')
        need(request['materializer_root_source_review']==ref(MATERIALIZER_REVIEW,MATERIALIZER_REVIEW_SHA),'fixed V3 root source review')
        need(request['runner_root_source_review']['path']==str(RUNNER_REVIEW),'fixed runner source review')
        runner_review=strict_json(metadata_read(request['runner_root_source_review']));source_review(runner_review,{str(SELF):source_sha,str(MATERIALIZER):MATERIALIZER_SHA,str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA,HISTORICAL_SUMMARY_SOURCE['path']:HISTORICAL_SUMMARY_SOURCE['sha256'],HISTORICAL_SUMMARY_POLICY['path']:HISTORICAL_SUMMARY_POLICY['sha256']},'capture runner')
        materializer_review=strict_json(metadata_read(request['materializer_root_source_review']));source_review(materializer_review,{str(MATERIALIZER):MATERIALIZER_SHA},'materializer V3')
        binding_raw=metadata_read(request['binding']);binding=strict_json(binding_raw);exact(binding,BINDING_FIELDS,'fixed root binding')
        need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and binding['issuer']=='root'and binding['proof_acceptance']is False and binding['full_port_complete']is False,'fixed root binding scope')
        request_chronology(request,binding,runner_review,materializer_review,outcome['started_utc'])
        materializer_source=metadata_read(request['materializer']);outcome['root_request']=ref(REQUEST,request_sha)
        files['declared_input_refs']=save_compact_metadata(ATTEMPT/'declared-input-refs.json',binding['input_refs']);outcome['declared_input_refs']=files['declared_input_refs']
        absent(DEST);inventory,total=preflight(binding['input_refs'])
        files['inventory']=save_compact_metadata(ATTEMPT/'input-inventory.json',inventory)
        buffers={}
        with(ATTEMPT/'first-pass.jsonl').open('xb')as log:
            created_logs.append(ATTEMPT/'first-pass.jsonl')
            for p,d in sorted(binding['input_refs'].items()):
                try:raw,observed,_=read_leaf(Path(p),d,True,inventory[p])
                except CaptureFailure as error:journal(log,error.observation);raise
                journal(log,observed);buffers[p]=raw;checked_inputs[p]=d;outcome['captured_input_count']+=1;outcome['captured_input_bytes']+=len(raw)
        need(outcome['captured_input_bytes']==total,'complete first pass byte census')
        result,history_raw,result_raw=full_prepare(materializer_source,binding,buffers);outcome['full_production_prepare_returned']=True
        with(ATTEMPT/'second-pass.jsonl').open('xb')as log:
            created_logs.append(ATTEMPT/'second-pass.jsonl')
            for p,d in sorted(binding['input_refs'].items()):
                try:_,observed,_=read_leaf(Path(p),d,False,inventory[p])
                except CaptureFailure as error:journal(log,error.observation);raise
                journal(log,observed);outcome['second_full_read_count']+=1
        for p,snapshot in inventory.items():check_identity(Path(p),snapshot);outcome['final_identity_check_count']+=1
        for observed in metadata:check_identity(Path(observed['path']),{'path':observed['path'],'expected_sha256':observed['expected_sha256'],'identity':observed['identity'],'ancestors':observed['ancestors']})
        files['metadata_capture']=save(ATTEMPT/'metadata-capture.json',metadata)
        need(outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==EXPECTED_FILES,'complete full passes and final identity census')
        absent(DEST);DEST.mkdir(exist_ok=False)
        files['history']=write_bytes(DEST/'post-disposition-history.json',history_raw)
        files['preparation_result']=write_bytes(DEST/'preparation-result.json',result_raw)
        outcome['fixed_outputs_complete']=True;code=0
    except BaseException as error:
        if isinstance(error,CaptureFailure):failure_observation=error.observation
        outcome.update(error={'type':type(error).__name__,'message':str(error)},traceback=traceback.format_exc())
    outcome.update(finished_utc=utc(),failure_observation=failure_observation)
    if owned:
        try:
            for p in created_logs:files[p.name]=ref(p,digest(p.read_bytes()))
            if 'metadata_capture'not in files:files['metadata_capture']=save(ATTEMPT/'metadata-capture.json',metadata)
            files['checked_input_refs']=save_compact_metadata(ATTEMPT/'checked-input-refs.json',checked_inputs)
            write_bytes(ATTEMPT/'outcome.json',envelope(outcome))
        except BaseException as error:
            outcome.update(fixed_outputs_complete=False,persistence_error={'type':type(error).__name__,'message':str(error)},persistence_traceback=traceback.format_exc());code=1
    print(envelope(outcome).decode(),end='');return code

if __name__=='__main__':raise SystemExit(main())
