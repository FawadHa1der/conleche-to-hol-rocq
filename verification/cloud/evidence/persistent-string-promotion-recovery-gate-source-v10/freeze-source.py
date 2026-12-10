"""Seal the explicit source-only selection. No runtime inputs are traversed."""
import hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v10'
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def digest(raw):return hashlib.sha256(raw).hexdigest()
def seal(path,value):
 raw=encode(value)
 with path.open('xb')as f:f.write(raw)
 return {'path':str(path),'sha256':digest(raw)}
selection=json.loads((H/'freeze-selection.json').read_bytes())
paths=[*selection['paths'],str(H/'freeze-selection.json'),str(H/'freeze-source.py')]
assert len(paths)==len(set(paths))
checked={};sizes={}
for name in paths:
 path=pathlib.Path(name);assert path.is_absolute()and str(path)==name and path.is_file()
 raw=path.read_bytes();checked[name]=digest(raw);sizes[name]=len(raw)
generation=json.loads((H/'source-generation-integrated.json').read_bytes())
for name in ('plan','outer','guard','helper','materializer_draft'):
 value=generation[name];assert checked[value['path']]==value['sha256']
assert generation['source_clearance_hashes_still_null']is True and generation['actual_anchor_reads_performed']is False
tests=json.loads((H/'source-test-results-integrated.json').read_bytes());assert tests['passed']==128 and all(c['passed']is True for c in tests['cases'])
selector=json.loads((H/'selector-results-integrated.json').read_bytes());assert selector['source_selection_passed']is True and selector['actual_prepare_or_materialize_called']is False
history=json.loads((H/'history-source-freeze-v2.json').read_bytes());assert history['author_checks']['count']==71 and history['author_checks']['all_passed']is True
for rel,d in history['source_files'].items():assert checked[str(R/rel)]==d
manifest=seal(H/'manifest.json',{'schema':'persistent_string_promotion_recovery_source_manifest_v10','checked_files':checked,'file_sizes':sizes,
 'scope':'Frozen source, inert protocol and explicitly fictional tests only. No actual preparation, capture, scan, gate, compiler or proof acceptance.',
 'actual_payload_archive_process_or_toolchain_binary_reads_performed':False,'source_current_canonical_after_promotion_claimed':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=seal(H/'freeze.json',{'schema':'persistent_string_promotion_recovery_source_freeze_v10','manifest':manifest,
 'plan':generation['plan'],'outer':generation['outer'],'guard':generation['guard'],'helper':generation['helper'],
 'source_migration':{'path':str(H/'source_migration.py'),'sha256':checked[str(H/'source_migration.py')]},
 'guard_command_template':{'path':str(H/'guard-command-template.json'),'sha256':checked[str(H/'guard-command-template.json')]},
 'materializer_draft':generation['materializer_draft'],'materializer_source_clearance_hashes_null':True,
 'author_migration_checks':128,'author_history_checks':71,'exact_source_selector_passed':True,
 'independent_and_root_source_review_still_required':True,'actual_boundary_or_gate_created':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=seal(C/'persistent-string-promotion-recovery-source-candidate-v10.json',{'schema':'persistent_string_promotion_recovery_source_candidate_v10',
 'status':'frozen_source_pending_independent_and_root_clearance','manifest':manifest,'freeze':freeze,
 'source_contract':{'path':str(H/'CONTRACT.md'),'sha256':checked[str(H/'CONTRACT.md')]},
 'plan':generation['plan'],'outer':generation['outer'],'guard':generation['guard'],'helper':generation['helper'],
 'materializer_draft':generation['materializer_draft'],'guard_command_template':{'path':str(H/'guard-command-template.json'),'sha256':checked[str(H/'guard-command-template.json')]},
 'source_root_review_path':str(C/'persistent-string-promotion-recovery-root-source-review-v10.json'),
 'source_peer_review_path':str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json'),
 'actual_anchors':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'checked_source_files':len(checked),'checked_source_bytes':sum(sizes.values()),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
