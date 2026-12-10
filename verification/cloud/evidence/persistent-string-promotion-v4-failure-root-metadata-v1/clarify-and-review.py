"""Additive metadata correction and source-only proof repair review."""
import collections, datetime, difflib, hashlib, json, re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
def ref(p):
    b=p.read_bytes(); return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,d):
    with p.open('x') as f: json.dump(d,f,indent=2,sort_keys=True); f.write('\n')
    return ref(p)
prior=C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json'
assert ref(prior)['sha256']=='2bdb3f82886e4c18636a9c2da751b88e1aa78e24dd35dcde7a1e7e76d86eb318'
d=json.loads(prior.read_text()); log=Path(d['retained_copies']['/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log']['path'])
assert ref(log)['sha256']==d['retained_copies']['/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log']['sha256']
rows=re.findall(r'(?m)^(\d+)/694 ([A-Za-z0-9_]+): (\w+)\s*$',log.read_text())
counts=dict(collections.Counter(x[2] for x in rows))
assert len(rows)==687 and [int(x[0]) for x in rows]==list(range(1,688))
assert counts=={'reused_partial_certificate':577,'compiled':110},counts
census=E/'persistent-string-promotion-generation4-preservation-source-v1/metadata-census.json'
assert ref(census)['sha256']=='81eaf472861597f04e1d1d409d8c3bf207665f84086fbee699251659ab7e8f80'
ce=json.loads(census.read_text()); assert ce['markers']==counts
controls=sorted(set(ce['prior_controls'])|{81687,81689,81690,81691,81694})
assert len(controls)==25 and len(ce['derived_leaders'])==349
clarification=save(C/'persistent-string-promotion-v4-failure-root-metadata-clarification-v1.json',{
 'schema':'persistent_string_promotion_v4_failure_root_metadata_clarification_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'prior_disposition':ref(prior),'preserved_log':ref(log),'metadata_census':ref(census),
 'correction':'The frozen disposition counted the nonexistent log token reused, yielding reuse_markers=0. The actual token is reused_partial_certificate. Correct count is577 reused +110 fresh =687 markers. Preserve the original disposition unchanged.',
 'correct_compile_markers':687,'correct_reused_partial_certificate_markers':577,'correct_fresh_compile_markers':110,
 'required_historical_leader_count':349,'required_control_pids':controls,'required_control_count':25,
 'additional_controls':[81687,81689,81690,81691,81694],
 'control_scope':'Include all four observed per-attempt launcher/sandbox ancestors plus producer81694 from113 receipt parent fields. Exclude persistent shared executor daemon599. No PID arithmetic and no fresh process absence claim.',
 'whole_failed_generation_archived':False,'fresh_current_absence_observed':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False})
H=E/'pool-copy0-loop-conversion-repair-source-v1'; before=H/'before/AguaLArenaPoolCopy0Loop.v'; after=H/'after/AguaLArenaPoolCopy0Loop.v'; patch=H/'proof-only.patch'; peer=H/'independent-source-review.json'
assert ref(before)['sha256']=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
assert ref(after)['sha256']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
assert ref(peer)['sha256']=='2c5313227124c66ce78129bb91f93cba655b889305282af57404e7b7d8d619f3'
bp=before.read_text(); ap=after.read_text(); anchor='Theorem copy0_body_success '
i=bp.index('Proof.',bp.index(anchor));j=bp.index('Qed.',i)
ai=ap.index('Proof.',ap.index(anchor));aj=ap.index('Qed.',ai)
assert bp[:i]==ap[:ai] and bp[j:]==ap[aj:]
assert ''.join(difflib.unified_diff(bp.splitlines(True),ap.splitlines(True),fromfile='a/rocq/AguaLArenaPoolCopy0Loop.v',tofile='b/rocq/AguaLArenaPoolCopy0Loop.v'))==patch.read_text()
paths=[R/'rocq/AguaLArenaPoolCopy0Loop.v',Path('/workspace/.proof-native/linux-generated/AguaLArenaPoolCopy0Loop.v'),Path('/workspace/.proof-native/linux-persistent-string-promotion-v4/AguaLArenaPoolCopy0Loop.v')]
assert all(ref(p)['sha256']==ref(before)['sha256'] for p in paths)
review=save(H/'root-source-review.json',{
 'schema':'pool_copy0_loop_conversion_repair_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewed_inputs':[ref(p) for p in [before,after,patch,peer,H/'diagnosis.json',H/'source-checks.json',*paths]],
 'source_review_passed':True,'only_copy0_body_success_proof_changed':True,'all_statements_definitions_and_other_bytes_unchanged':True,
 'review':'Retaining the outer Seq bind matches the actual step semantics. Existing load and bound case splits then permit cbn [bind]. This addresses the observed non-definitional bind associativity without new premises or opacity changes.',
 'canonical_source_replaced':False,'failed_generation_modified':False,'compiler_executed':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False,
 'next_step':'Preserve the whole failed generation, then use this candidate in a fresh reviewed source generation and actual Rocq replay.'})
print(json.dumps({'clarification':clarification,'repair_root_review':review,'full_port_complete':False}))
