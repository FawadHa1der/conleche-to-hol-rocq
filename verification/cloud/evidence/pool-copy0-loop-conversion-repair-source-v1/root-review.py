"""Source-only byte review of the PoolCopy0Loop proof repair."""
import datetime,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); H=R/'verification/cloud/evidence/pool-copy0-loop-conversion-repair-source-v1'
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
before=H/'before/AguaLArenaPoolCopy0Loop.v';after=H/'after/AguaLArenaPoolCopy0Loop.v';patch=H/'proof-only.patch';peer=H/'independent-source-review.json'
assert ref(before)['sha256']=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
assert ref(after)['sha256']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
assert ref(peer)['sha256']=='2c5313227124c66ce78129bb91f93cba655b889305282af57404e7b7d8d619f3'
bp=before.read_text();ap=after.read_text();anchor='Theorem copy0_body_success '
i=bp.index('Proof.',bp.index(anchor));j=bp.index('Qed.',i);ai=ap.index('Proof.',ap.index(anchor));aj=ap.index('Qed.',ai)
assert bp[:i]==ap[:ai] and bp[j:]==ap[aj:]
assert ''.join(difflib.unified_diff(bp.splitlines(True),ap.splitlines(True),fromfile='a/rocq/AguaLArenaPoolCopy0Loop.v',tofile='b/rocq/AguaLArenaPoolCopy0Loop.v'))==patch.read_text()
paths=[R/'rocq/AguaLArenaPoolCopy0Loop.v',Path('/workspace/.proof-native/linux-persistent-string-promotion-v4/AguaLArenaPoolCopy0Loop.v')]
assert all(ref(p)['sha256']==ref(before)['sha256'] for p in paths)
p=H/'root-source-review.json'
d={'schema':'pool_copy0_loop_conversion_repair_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewed_inputs':[ref(x) for x in [before,after,patch,peer,H/'diagnosis.json',H/'source-checks.json',*paths]],
 'source_review_passed':True,'only_copy0_body_success_proof_changed':True,'all_statements_definitions_and_other_bytes_unchanged':True,
 'review':'Retaining the outer Seq bind matches the actual step semantics. Existing load and bound case splits then permit cbn [bind]. This addresses non-definitional bind associativity without new premises or opacity changes.',
 'canonical_source_replaced':False,'failed_generation_modified':False,'compiler_executed':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False,
 'next_step':'Preserve the whole failed generation, then use this candidate in a fresh reviewed source generation and actual Rocq replay.'}
with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':ref(p),'full_port_complete':False}))
