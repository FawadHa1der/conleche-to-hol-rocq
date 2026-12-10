"""Retained metadata only: the failed null-session archive attempt, subsequently preserved.

Never opens the archive, live canonical proof source, runtime payloads, or /proc.
The final archive digest is an authenticated descriptor, not a peer byte check.
"""
import datetime,hashlib,json,math,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'; H=Path(__file__).parent
O=E/'persistent-string-promotion-generation4-preservation-actual-v1'; D=E/'persistent-string-promotion-failure-v4'
ARCHIVE=D/'whole-failed-generation.tar.gz'; CANONICAL=R/'rocq/AguaLArenaPoolCopy0Loop.v'
checked={}; checks=[]
def need(v,m):
    if not v: raise ValueError(m)
def yes(m,v): need(v,m); checks.append(m)
def digest(b): return hashlib.sha256(b).hexdigest()
def ref(p,h): return {'path':str(p),'sha256':h}
def raw(p,h):
    p=Path(p); need(p.is_relative_to(C) and p!=ARCHIVE and p!=CANONICAL,'finite metadata/source only')
    s=p.lstat(); need(stat.S_ISREG(s.st_mode) and s.st_nlink==1 and p.resolve(strict=True)==p and 0<=s.st_size<=64*2**20,'bounded canonical metadata')
    b=p.read_bytes(); need(digest(b)==h and p.lstat()==s,'metadata hash/identity'); checked[str(p)]=h; return b
def strict(b):
    def pairs(rows):
        d={}
        for k,v in rows: need(k not in d,'duplicate JSON key');d[k]=v
        return d
    def constant(v): raise ValueError('nonfinite JSON')
    return json.loads(b,object_pairs_hook=pairs,parse_constant=constant)
def doc(p,h): return strict(raw(p,h))
def utc(v):
    d=datetime.datetime.fromisoformat(v); need(d.utcoffset()==datetime.timedelta(0),'UTC timestamp');return d
def flags(o):need(o['proof_acceptance']is False and o['full_port_complete']is False,'no proof acceptance')
def save(name,obj):
    p=H/name
    with p.open('x') as f:json.dump(obj,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return ref(p,digest(p.read_bytes()))

old_review_ref=ref(C/'persistent-string-promotion-generation4-preservation-independent-actual-review-v1.json','dcc2ff56604d1834172b86156b4449525a0e65f1e997bf51a174b68591fcaf7b')
old_review=doc(**{'p':old_review_ref['path'],'h':old_review_ref['sha256']})
details_ref=ref(E/'persistent-string-promotion-generation4-preservation-independent-actual-v1/review-details.json','771c2d36cd0d5ce19ce159e7c637db47031cfb25302a5589cf21c63fbb7060fe')
details=doc(details_ref['path'],details_ref['sha256']);flags(details);flags(old_review)
yes('prior successful preservation metadata review is sealed and scope-explicit',details['metadata_review_passed']is True and details['check_count']==39 and details['blocking_findings']==[] and details['independent_archive_payload_rehash_performed']is False and details['independent_archive_decode_or_tar_member_byte_read_performed']is False and details['live_canonical_source_opened_or_old_hash_asserted']is False)
failure_ref=ref(C/'persistent-string-promotion-generation4-preservation-attempt01-root-failure-v1.json','1d8a6f85ac59f4156016309cbe2c7aec9c4cc6f5459d4a9bfafc1b544fb6b0c5')
failure=doc(failure_ref['path'],failure_ref['sha256']);flags(failure)
yes('failed root disposition preserves actual null and no archive creation',failure['actual_tool_session']is None and failure['actual_tool_terminal_exit_code']==1 and failure['actual_tool_terminal_chunk']=='3c7b87' and failure['archive_destination_absent']is True and failure['whole_generation_preserved']is False and failure['original_failed_build_or_source_modified']is False)
history=doc(E/'persistent-string-promotion-generation4-preservation-source-v2/admission-history.json','4a30702f95dda1e7647a9d2942d6c76e0929981df0e1922b33ca0ba94494409a')
controls=doc(E/'persistent-string-promotion-generation4-preservation-source-v2/complete-control-pins.json','f3bd7d197b4dbc969f27f277e75f08e55b8cdd920369614d975ecfb8e9dfed79')
failed_ref=history['failed_archive_tool_collection']; collection=doc(failed_ref['path'],failed_ref['sha256'])
outcome=doc(O/'outer-outcome.json',controls[str(O/'outer-outcome.json')])
helper_path=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py'; helper_sha='424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'
helper=raw(helper_path,helper_sha); ns={'__name__':'_metadata_only_pure_helper','__file__':str(helper_path)};exec(compile(helper,str(helper_path),'exec',dont_inherit=True,optimize=0),ns)
post_path=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'; post=raw(post_path,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
template=doc(E/'persistent-string-promotion-generation4-preservation-root-source-v2/command-template.json','aaa1d46e24a8b9ee112bf2a58edc91d1b83d407136d3b04e31cf2466dd380eab')
argv=template['argv'];root_source=doc(argv[7],argv[8]);raw(argv[5],argv[6]);flags(root_source);flags(template)
yes('independent pinned inert template derives exact nine argv',len(argv)==9 and template['actual_dispatch_performed_by_template']is False and template['cwd']==str(R) and root_source['source_review_passed']is True)
ns['v10_collection_validator'](post,ns['V10_FULL_COLLECTION_SCHEMA'],1)(collection,argv,outcome)
yes('unchanged full11 specialization authenticates null session synchronous actual exit1',collection['session_id']is None and collection['collections']==[] and collection['tool_result']['chunk_id']=='3c7b87' and collection['tool_result']['exit_code']==1 and 'session_id'not in collection['tool_result'])
yes('V10 null key is exact collection descriptor and never fabricated session',ns['v10_history_key']({'session_id':None,'collection_schema':collection['schema'],'collection':failed_ref})==('exact_collection',failed_ref['path'],failed_ref['sha256']))
yes('failed outer exact12 fields and no acceptance',set(outcome)==set('attempt command_argv finished_utc full_port_complete outer_exit_code proof_acceptance receipt_sha256 runner_status schema started_utc status usable_as_origin'.split()) and outcome['schema']==ns['V10_FULL_OUTCOME_SCHEMA'] and outcome['outer_exit_code']==1 and outcome['runner_status']=='command_failed' and outcome['status']=='preservation_failed' and outcome['usable_as_origin']is False)
flags(outcome)
retained={}
for original,d in failure['retained_attempt_files'].items():
    b=raw(d['path'],d['sha256']);need(len(b)==d['bytes'],'retained raw file size');retained[Path(original).name]=b
yes('all five raw attempt metadata copies authenticated',set(retained)=={'admission.json','command.log','receipt.json','request.json','samples.jsonl'})
receipt=strict(retained['receipt.json']);request=strict(retained['request.json']);flags(receipt);flags(request)
yes('actual failed supervised receipt matches outer and root identity',digest(retained['receipt.json'])==outcome['receipt_sha256'] and receipt['leader']==failure['worker_leader'] and receipt['leader']=={'pid':87178,'pgrp':87178,'ppid':87175,'rss_bytes':0,'start_ticks':3237485,'state':'R'} and receipt['status']=='command_failed' and type(receipt['exit_code'])is int and receipt['exit_code']==1 and receipt['failure']=='RuntimeError: nonzero command exit' and 'outputs'not in receipt)
recipe=doc(E/'persistent-string-promotion-generation4-preservation-source-v1/launch-recipe.json','e35bdef201dfc2511f25719981f174b23f1017847ffc10c18e62fe166f7eb0d9')
loader=raw(recipe['loader']['path'],recipe['loader']['sha256']).decode();worker=recipe['worker'];raw(worker['path'],worker['sha256'])
expected_worker=[recipe['python']['path'],'-I','-B','-c',loader,worker['path'],worker['sha256']]
yes('failed receipt exact reviewed worker source/runner/executable provenance',receipt['command']==expected_worker==recipe['worker_command_argv']==outcome['command_argv'] and receipt['executable']==recipe['python'] and receipt['runner_sha256']==recipe['runner']['sha256'] and receipt['cwd']==str(R) and argv[4]==loader)
yes('request binds all initial failed receipt fields',request['status']=='not_started' and request['failure']is None and request['exit_code']is None and all(request[k]==receipt[k] for k in request if k not in {'status','failure','exit_code'}))
yes('all raw receipt evidence hash declarations match retained bytes',receipt['evidence_files']=={n:digest(b)for n,b in retained.items()if n!='receipt.json'})
yes('retained traceback proves missing canonical PINS key',b'KeyError' in retained['command.log'] and str(CANONICAL).encode()in retained['command.log'] and b'PINS[SOURCE]'in retained['command.log'])
preflight=doc(O/'preflight.json',controls[str(O/'preflight.json')]);start=doc(O/'launch-start.json',controls[str(O/'launch-start.json')]);absence=doc(O/'group-absence.json',controls[str(O/'group-absence.json')])
expected_inputs=dict(preflight['checked_inputs'])
for p in (O/'preflight.json',O/'launch-start.json',O/'group-absence.json'):need(str(p)not in expected_inputs,'runtime inputs exclusive');expected_inputs[str(p)]=controls[str(p)]
yes('complete1028 failed receipt inputs equal retained preflight plus three runtime controls',len(receipt['inputs'])==1028 and receipt['inputs']==expected_inputs and all(receipt['inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items()))
yes('failed receipt unchanged timeout RSS reserve and destinations',receipt['policy']['timeout_seconds']==600 and receipt['policy']['rss_cap_bytes']==2*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and receipt['policy']['sampling_seconds']==0.1 and receipt['expected_outputs']==recipe['expected_output_paths'])
yes('failed actual metadata chronology',utc(start['recorded_utc'])<=utc(outcome['started_utc'])<=utc(receipt['started_utc'])<=utc(receipt['finished_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(failure['recorded_utc']))

manifest_ref=old_review['whole_generation_manifest'];manifest=doc(manifest_ref['path'],manifest_ref['sha256']);flags(manifest)
before=doc(D/'inventory-before.json','bf1834c02f90f3ac514dd6fc32e64799413ad05dc75c9f98f3006927a0651394');after=doc(D/'inventory-after.json','bf1834c02f90f3ac514dd6fc32e64799413ad05dc75c9f98f3006927a0651394')
yes('complete13339 retained before and after inventories identical',before==after and len(before)==13339)
def archived(p,h,size=None):
    build='/workspace/.proof-native/linux-persistent-string-promotion-v4/'
    key='generation/'+p.removeprefix(build) if p.startswith(build) else 'controls/'+p.lstrip('/')
    row=before[key];need(row['kind']=='file' and row['path']==p and row['sha256']==h,'exact archived historical file row')
    if size is not None:need(row['size']==size,'archived historical metadata size')
    return key
covered=[]
for original,d in failure['retained_attempt_files'].items():
    covered.append(archived(original,d['sha256'],d['bytes']));covered.append(archived(d['path'],d['sha256'],d['bytes']))
yes('all five original and five retained raw failed-attempt files archived',len(set(covered))==10)
for p,h in receipt['inputs'].items():archived(p,h)
yes('all1028 failed attempt input declarations have exact archive inventory membership',len(receipt['inputs'])==1028)
for p in (O/'tool-terminal-collection.json',O/'outer-outcome.json',O/'preflight.json',O/'launch-start.json',O/'group-absence.json'):archived(str(p),controls[str(p)])
yes('failed full tool collection and all outer controls archived',True)
before_ref=details['retained_before_source'];before_bytes=raw(before_ref['path'],before_ref['sha256']);archived(str(CANONICAL),before_ref['sha256'],len(before_bytes))
yes('historical canonical source joined only to retained before source',before_ref['path']==str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v') and str(CANONICAL)not in checked and before_ref['sha256']=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
successful_ref=old_review['preservation_collections'][0];successful=doc(successful_ref['path'],successful_ref['sha256']);success_out=doc(E/'persistent-string-promotion-generation4-preservation-actual-v2/outer-outcome.json','ad1a034f4de1a231a28d20f875b6f12eb97007a7e9567925424e74dff3680a08')
root_actual_ref=ref(C/'persistent-string-promotion-generation4-preservation-root-actual-review-v1.json','a70c1c8b32dacf0069d7a5abbd6165abc767d49ec8b6eae1caef803f63b02ded');root_actual=doc(root_actual_ref['path'],root_actual_ref['sha256']);flags(root_actual)
yes('successful46479 preservation is later than exact failed null collection',successful['session_id']==46479 and successful['tool_result']['exit_code']==0 and successful['tool_result']['chunk_id']=='8fda98' and utc(collection['recorded_utc'])<=utc(success_out['started_utc'])<=utc(success_out['finished_utc'])<=utc(successful['recorded_utc']))
yes('same authenticated archive descriptor and complete worker observations back both reviews',details['archive_descriptor_only']==manifest['archive'] and details['whole_generation_preserved']is True and details['originals_unchanged_during_worker_observation']is True and details['preserved_failed_attempt_input_declarations']==1028 and old_review['whole_generation_preserved']is True and old_review['originals_unchanged']is True)
now=datetime.datetime.now(datetime.timezone.utc).isoformat();yes('peer chronology follows actual successful terminal and existing evidence',utc(now)>=utc(successful['recorded_utc']) and utc(now)>=utc(details['recorded_utc']))
result={'schema':'promotion_generation4_failed_preservation_attempt_independent_metadata_review_v1','recorded_utc':now,'reviewer':'v8_binder_resume','metadata_review_passed':True,'check_count':len(checks),'checks':checks,'failed_collection':failed_ref,'failed_tool_session':None,'actual_terminal_chunk':'3c7b87','actual_terminal_exit_code':1,'failed_receipt':ref(O/'failed-attempt/receipt.json',outcome['receipt_sha256']),'failed_root_disposition':failure_ref,'successful_preservation_collections':[successful_ref],'whole_generation_manifest':manifest_ref,'archive_descriptor_only':manifest['archive'],'preservation_basis':'The source-reviewed successful worker46479 performed complete gzip/tar/member readback and three inventory comparisons. Exact retained actual terminal/receipt/output metadata were independently reviewed in the bound prior detailed review; this review additionally authenticates null failed attempt metadata and exact full inventory membership. Root separately hashed archive bytes.','prior_successful_preservation_review':old_review_ref,'prior_successful_preservation_scope':details_ref,'root_actual_review':root_actual_ref,'helper_interface':ref(helper_path,helper_sha),'preserved_failed_receipt_input_declarations':1028,'preserved_raw_original_and_copy_files':covered,'retained_before_source':before_ref,'metadata_and_source_files_independently_hashed':checked,'whole_generation_preserved':True,'originals_unchanged':True,'archive_digest_is_authenticated_descriptor_not_peer_rehash':True,'independent_archive_payload_read_hash_or_decode':False,'independent_runtime_payload_rehash':False,'live_canonical_source_opened_or_old_hash_asserted':False,'current_process_resource_lock_job_or_compiler_action':False,'usable_as_origin':False,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
result_ref=save('review-details.json',result)
print(json.dumps({'result':result_ref,'check_count':len(checks),'metadata_files':len(checked),'archive_bytes_opened':False,'all_passed':True},sort_keys=True))
