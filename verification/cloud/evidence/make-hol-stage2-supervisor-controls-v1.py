"""Additive repository-source control successor; never executes any control."""
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OLD=C/'evidence/hol-dynamic-stage2-linux-source-v1'
DEST=C/'evidence/hol-dynamic-stage2-linux-supervisor-source-v1/controls-v3'
plan_bytes=(OLD/'source-plan-v1.json').read_bytes()
assert hashlib.sha256(plan_bytes).hexdigest()=='a16f00dc4a2f27dc7809aebb18166c4813690e9060c7f8491f88f8fee2539af3'
plan=json.loads(plan_bytes)
units={plan['bootstrap']['unit']:plan['bootstrap']['template_sha256']}
units.update({r['unit']:r['template_sha256']for r in plan['load_rows']if r['template_sha256']is not None})
DEST.mkdir(parents=True)
records=[]
for unit,pin in units.items():
    name=unit.lower()+'.ml.in';before=(OLD/'controls-v2'/name).read_bytes()
    assert hashlib.sha256(before).hexdigest()==pin
    source=before.decode();marker='let require_exit phase pid =\n  match Unix.waitpid [] pid with'
    assert source.count(marker)==1
    source=source.replace(marker,'let require_exit phase pid =\n  (* Retain the nested zombie until the external host observes its actual\n     PID/starttime and Linux wait-format status. Then permit the real parent\n     to reap it. A process-written exit marker is not host wait evidence. *)\n  wait (phase ^ "-reap-ack.txt") [nonce;request_digest;string_of_int pid];\n  match Unix.waitpid [] pid with')
    if unit=='Native_dynamic_restore_stage2_server':
        marker='  flush_all ();\n  match Unix.fork () with'
        assert source.count(marker)==1
        source=source.replace(marker,'  emit_state "POSTAUDIT";\n  write "postaudit-ready.txt" (identity "postaudit-ready");\n  wait "terminal-fork-ack.txt" [nonce;request_digest;string_of_int (Unix.getpid ())];\n'+marker)
    after=source.encode()
    with (DEST/name).open('xb')as out:out.write(after)
    records.append({'unit':unit,'prior_template_sha256':pin,'successor_template_sha256':hashlib.sha256(after).hexdigest(),'source':str((DEST/name).relative_to(R))})
with (DEST/'template-lineage-v1.json').open('x')as out:
    json.dump({'schema':'hol_stage2_supervisor_control_successors_v1','templates':records,'original33_sources_changed':False,'load_order_changed':False,'compile_count_changed':False,'actual_rendered_configuration':None,'actual_compilation':None,'execution_authorized':False,'full_port_complete':False},out,indent=2,sort_keys=True);out.write('\n')
print('Three additive source-only control successors generated.')
