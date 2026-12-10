"""Seal only the explicitly named source/review evidence; no runtime refs followed."""
import datetime, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v10'
P=E/'persistent-string-promotion-recovery-independent-source-v10'
CH=E/'persistent-string-promotion-v10-migration-interface-peer-v1'
REPORT=C/'persistent-string-promotion-recovery-independent-source-review-v10.json'
checked={}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path,pin=None):
 raw=path.read_bytes();h=digest(raw)
 if pin is not None:assert h==pin,str(path)
 assert str(path)not in checked or checked[str(path)]==h
 checked[str(path)]=h;return raw
def doc(path,pin=None):return json.loads(read(path,pin))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
def save(path,value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with path.open('xb')as stream:stream.write(raw)
 return {'path':str(path),'sha256':digest(raw)}
candidate_path=C/'persistent-string-promotion-recovery-source-candidate-v10.json'
candidate=doc(candidate_path,'99b9e94752290ee7fe5f8044f4d2ccdffc8cf6a03e3cc01ddae33925154c16a2')
manifest=doc(H/'manifest.json','51e7722a29a96baaef3fbb223cc6e0820c6e81428955029d13ff5c0d142d944e')
freeze=doc(H/'freeze.json','7febf73dac61040640600b78e2c9ca010e152160a21277409f31256a95486064')
assert len(manifest['checked_files'])==98
for path,h in manifest['checked_files'].items():
 assert path.startswith(str(C)+'/')
 raw=read(Path(path),h);assert len(raw)==manifest['file_sizes'][path]
assert sum(manifest['file_sizes'].values())==2611288
assert candidate['manifest']==ref(H/'manifest.json')and candidate['freeze']==ref(H/'freeze.json')
assert all(candidate[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for key in ('plan','outer','guard','helper','materializer_draft','guard_command_template'):
 assert candidate[key]==freeze[key]and checked[candidate[key]['path']]==candidate[key]['sha256']

# Finite source-only supplements, not any metadata refs they contain.
read(E/'persistent-string-promotion-v10-history-source-tool-collection-v1.json','6daac9622b347374c14d009d71bf573e9984c32e4fb45d64d973cc34a92abd35')
supplement=E/'persistent-string-promotion-recovery-source-freeze-collection-v10.json'
assert digest(read(supplement)).startswith('64957690')
for directory in (P,CH):
 for path in sorted(directory.rglob('*')):
  if path.is_file():read(path)
child=doc(CH/'review.json','56487f722e0bc0c6d1351dd18ac6611c5f194720fcc8aec3ad014cffe24a2c66')
doc(CH/'retained-draft-source-clarification-v1.json','16cb92d98b7f301a66c27e224c18566edc526fd256fa59dab625ee1a3c472ce7')
assert child['source_review_passed']is True and child['blocking_findings']==[]

old_template=doc(E/'persistent-string-promotion-gate-materialization-source-v1/guard-command-template.json')
template=doc(H/'guard-command-template.json','a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3')
assert len(template['argv'])==len(old_template['argv'])==9
assert template['argv'][:5]==old_template['argv'][:5]and template['argv'][8]is old_template['argv'][8]is None
assert template['argv'][5:7]==[candidate['guard']['path'],candidate['guard']['sha256']]
assert template['argv'][7]==str(E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json')
assert template['actual_gate']is None and template['actual_command_request']is None
assert all(template[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))

cases={}
for name,count in [('integration-results.json',97),('history-independent-results.json',23),('final-binding-results.json',17)]:
 value=doc(P/name);assert value['passed']==count;cases[name]=count
assert child['checks']['fictional_interface_cases']==36
assert doc(P/'final-reproduced-source-test-results.json')['passed']==128
assert read(P/'final-reproduced-source-test-results.json')==read(H/'source-test-results-integrated.json')
assert read(P/'final-reproduced-selector-results.json')==read(H/'selector-results-integrated.json')
assert doc(P/'reproduced-history-final-results.json')['check_count']==71
assert read(P/'reproduced-history-final-results.json')==read(H/'history-source-checks-v2.json')
assert doc(P/'helper-predecessor-witness-attempt01-tool-collection.json')['result']['exit_code']==1
assert doc(P/'helper-predecessor-witness-attempt02-tool-collection.json')['result']['exit_code']==0

now=datetime.datetime.now(datetime.timezone.utc).isoformat()
report={'schema':'persistent_string_promotion_recovery_independent_source_review_v10',
 'reviewer':'hol_outer_peer','recorded_utc':now,'source_review_passed':True,'blocking_findings':[],
 'candidate':ref(candidate_path),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),
 **{key:candidate[key]for key in ('plan','outer','guard','helper','materializer_draft','guard_command_template')},
 'migration':freeze['source_migration'],'source_contract':candidate['source_contract'],
 'checked_files':dict(sorted(checked.items())),
 'verification':{'author_migration_cases_reproduced_byte_identically':128,'author_history_cases_reproduced_byte_identically':71,
 'exact_source_selector_reproduced_byte_identically':True,'independent_migration_interface_cases':36,
 'independent_history_and_receipt_cases':23,'independent_ast_and_routing_checks':97,'independent_descriptor_wiring_checks':17,
 'independent_total':173,'author_source_files_rehashed':98,'inert_guard_template_loader_and_9arg_conservation_verified':True},
 'reviewed_constraints':[
  'Every prior outer/guard definition remains; only two old functions in each change. V5 changes only the three declared pure functions; Memory, RetainedSnapshot, prepared-view retrieval and materialize remain identical.',
  'The complete old V4 recipe and V6 source/predecessor predicates still execute. Only canonical Loop5bad requests map to the fixed retained-before5bad bytes; backend observations remain at the actual retained path.',
  'The current recipe separately authenticates canonical Loop9b and all other693 exact old source hashes/imports/order. Producer/origin replay, resource policy, physical finish, fresh scan and gate lifetime are preserved.',
  'Whole failed-session35992 provenance, exact canonical/staged old-source archive inventory membership and independent preservation review are required before redirection. The full later-history validator remains mandatory.',
  'The rejected fixture17581 stays a retained incident without an invented ordinary command receipt or process identity.',
  'The V10 helper preserves every old function except later_history and keeps the old positive-session branch. Its preservation-only full11 branch specializes exactly schema, expected actual exit0/1 and sorted default-space stdout of the pinned validator; returned bytes are never normalized.',
  'Null sessions remain null and resolve internally by exact collection descriptors. Complete actual receipt/control unions, chronology and descriptor-linked independent preservation remain mandatory.',
  'The preservation receipt binds actual returned attempt/receipt hash, reviewed command/runner/Python/policy/input union and exact four success outputs. Failure may honestly retain empty outputs.',
  'Historical archive source-map redirection requires the exact canonical-old pair and the same fixed provenanced before path+digest; all other source and input pins remain mandatory.',
  'The pure draft keeps explicit canonical Python observation, lexical historical alias observation, complete selected V9 closure and exact prepared Snapshot carry through the unchanged seven-tuple API.',
  'The inert9argv command template selects only the guard checked-buffer route; gate hash and actual request remain null.'
 ],
 'preserved_predecessor_evidence':{
  'source_hash_refusal':ref(P/'helper-predecessor-witness-attempt01-tool-collection.json'),
  'corrected_retained_predecessor_witness':ref(P/'helper-predecessor-witness.json'),
  'explanation':'The first witness command refused on the expected source hash while the author draft advanced. The exact retained predecessor then accepted two labeled fictional helper-level witnesses; final helper424a rejects both. No actual job or payload operation occurred.',
  'draft_source_snapshot':ref(P/'draft-input-snapshot.json'),
  'child_retained_draft_clarification':ref(CH/'retained-draft-source-clarification-v1.json')},
 'limitations':[
  'Source and fictional tests only; no actual payload/archive/process/resource/job/compiler/Git access, current canonical proof-source observation, complete actual preparation, gate issue or kernel acceptance.',
  'Protocol fixture readers and prior recipe authority are explicitly mocked where stated. Independent history tests mock only the template and receipt collaborators; exact receipt helper and migration byte authentication are checked separately with fictional inputs.',
  'The old helper66-case reproduction and draft128-case reproduction are preserved historical evidence and are not added to the final199 author-case count.',
  'The reviewed V5 materializer draft deliberately retains null V10 source-review hashes and is not ready for actual preparation. A separate final file may fill only those two descriptors after root clearance.',
  'Root must independently validate actual preservation provenance, complete current history, canonical input capture, fresh absence/resources and exact final dispatch. This review grants no runtime authority.'
 ],
 'actual_prepare_or_materialize_called':False,'actual_payload_archive_process_or_job_reads':False,
 'current_canonical_proof_source_bytes_rehashed':False,'execution_authorization':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
report_ref=save(REPORT,report)
manifest_ref=save(P/'manifest.json',{'schema':'v10_independent_source_review_manifest_v1','checked_files':{**dict(sorted(checked.items())),report_ref['path']:report_ref['sha256']},'scope':'Named source/fictional test records only; historical labels remain historical.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=save(P/'freeze.json',{'schema':'v10_independent_source_review_freeze_v1','review':report_ref,'manifest':manifest_ref,'source_review_passed':True,'blocking_findings':[],'checked_files_count':len(checked),'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'checked_files':len(checked),'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
