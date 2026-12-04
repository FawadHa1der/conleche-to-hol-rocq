#!/usr/bin/env python3
"""Independent targeted pure V2 checks; no actual proof generation accessed."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import copy
import json
import tempfile
from unittest.mock import patch

CLOUD = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CLOUD))
from failed_main_prefix_test_support_v2 import fake_only, readonly, sha
from test_rocq_failed_main_prefix_v2 import Case, C, producer, reviewer

OUT = CLOUD / 'evidence/failed-main-prefix-independent-source-v2'
OUT.mkdir(exist_ok=False)
results=[]
def put(p,v):
    if p.exists():p.chmod(0o644)
    p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def check(label, expected_reject, call):
    try:
        value=call();row={'case':label,'rejected':False,'expected_reject':expected_reject}
        if type(value)is dict:row['status']=value.get('status')
    except Exception as exc:
        row={'case':label,'rejected':True,'expected_reject':expected_reject,'exception':type(exc).__name__+': '+str(exc)}
    row['matched_expectation']=row['rejected']==expected_reject
    results.append(row);put(OUT/'results-in-progress.json',results);print(json.dumps(row),flush=True)

with tempfile.TemporaryDirectory(prefix='independent-failed-prefix-v2-')as td,fake_only():
    base=Path(td);case=Case(base)
    result=case.run()
    if result['status']!='new_closed_prefix_recursive_kernel_passed':raise RuntimeError(result.get('exception'))
    check('complete_fake_readonly_audit',False,case.audit)
    prepared,_=C.verify_prepared(case.build,case.request_sha,case.preflight_sha,producer.SELF_SHA)
    result_path=case.build/'failed-main-prefix-result.json'
    base_result=C.ext.read(result_path);receipt_path=Path(base_result['commands'][-1]['receipt']);attempt=receipt_path.parent
    postpath=case.build/'environment-results/recursive_kernel.json'
    saved={p:(p.read_bytes(),p.stat().st_mode)for p in [result_path,postpath,*attempt.iterdir()]}
    command,inputs,limits=C.command_spec('recursive_kernel',prepared)
    inputs += [case.build/'environment-applications/recursive_kernel.json']
    toolsha=prepared['info']['tool_sha256']['coqchk']
    def raw():
        with readonly():return C.check_new_receipt(C.Audit(),C.ext.receipt_ref(receipt_path),command,case.build,inputs,[],toolsha,limits)
    def restore():
        for p in attempt.iterdir():
            if p not in saved:p.unlink()
        for p,(b,mode)in saved.items():p.chmod(0o600);p.write_bytes(b);p.chmod(mode)
    def sample_edit(fn):
        p=attempt/'samples.jsonl';rows=[json.loads(line)for line in p.read_text().splitlines()];fn(rows)
        p.chmod(0o644);p.write_text(''.join(json.dumps(r)+'\n'for r in rows))
    attacks=[
        ('receipt_schema_bool',lambda r,q:r.update(schema=True)),
        ('receipt_schema_float',lambda r,q:r.update(schema=1.0)),
        ('request_schema_wrong',lambda r,q:q.update(schema='wrong')),
        ('receipt_scope',lambda r,q:r.update(scope='accepted')),
        ('request_scope',lambda r,q:q.update(scope='accepted')),
        ('request_status',lambda r,q:q.update(status='running')),
        ('request_exit_false',lambda r,q:q.update(exit_code=False)),
        ('request_failure',lambda r,q:q.update(failure='failure')),
        ('start_time_mismatch',lambda r,q:r.update(started_utc='2026-02-01T00:00:00+00:00')),
        ('receipt_schema_missing',lambda r,q:r.pop('schema')),
        ('request_extra_key',lambda r,q:q.update(unknown=True)),
        ('receipt_extra_key',lambda r,q:r.update(unknown=True)),
        ('extra_raw_file',lambda r,q:(attempt/'extra.raw').write_text('extra')),
        ('request_only_timeout_float',lambda r,q:q['policy'].update(timeout_seconds=3600.0)),
        ('request_only_rss_float',lambda r,q:q['policy'].update(rss_cap_bytes=float(16*C.GIB))),
        ('request_only_reserve_float',lambda r,q:q['policy'].update(reserve_bytes=float(7*C.GIB))),
        ('paired_timeout_float',lambda r,q:(q['policy'].update(timeout_seconds=3600.0),r['policy'].update(timeout_seconds=3600.0))),
        ('paired_rss_float',lambda r,q:(q['policy'].update(rss_cap_bytes=float(16*C.GIB)),r['policy'].update(rss_cap_bytes=float(16*C.GIB)))),
        ('paired_policy_extra_key',lambda r,q:(q['policy'].update(extra=True),r['policy'].update(extra=True))),
        ('terminal_elapsed_over_cap',lambda r,q:r.update(elapsed_seconds=3600.000001)),
        ('terminal_elapsed_boolean',lambda r,q:r.update(elapsed_seconds=True)),
        ('leader_parent_boolean',lambda r,q:r['leader'].update(ppid=True)),
        ('cumulative_rusage_float',lambda r,q:r.update(children_peak_rss_kib=1.0)),
        ('sample_elapsed_boolean',lambda r,q:sample_edit(lambda rows:rows[0].update(elapsed_seconds=True))),
        ('sample_unknown_key',lambda r,q:sample_edit(lambda rows:rows[0].update(extra=True))),
        ('sample_oom_boolean',lambda r,q:sample_edit(lambda rows:rows[0]['memory']['cgroups'][0]['events'].update(oom=False))),
    ]
    for label,change in attacks:
        r=C.ext.read(receipt_path);q=C.ext.read(attempt/'request.json');change(r,q);put(attempt/'request.json',q)
        r['evidence_files']={p.name:sha(p)for p in attempt.iterdir()if p!=receipt_path};put(receipt_path,r)
        check(label,True,raw)
        restore()
    # Boundary is accepted without altering the role cap or historical runner.
    r=C.ext.read(receipt_path);r['elapsed_seconds']=3600;put(receipt_path,r)
    check('terminal_elapsed_exact_cap',False,raw);restore()
    # End-to-end completed review must call the strict checker, not bypass it.
    r=C.ext.read(receipt_path);q=C.ext.read(attempt/'request.json')
    for row in (r,q):row['policy']['timeout_seconds']=3600.0
    put(attempt/'request.json',q);r['evidence_files']['request.json']=sha(attempt/'request.json');put(receipt_path,r)
    res=copy.deepcopy(base_result);res['commands'][-1]['receipt_sha256']=sha(receipt_path)
    post=C.ext.read(postpath);post['receipt_sha256']=sha(receipt_path);put(postpath,post);put(result_path,res)
    check('completed_auditor_paired_policy_float',True,case.audit);restore()
    # Both runtime nodes are preflight-pinned real directories, before execution
    # and in the completed auditor's terminal retained observer.
    for name in ('runtime-home','runtime-tmp'):
        p=case.build/name;retained=base/(name+'-saved');external=base/(name+'-external');external.mkdir(mode=0o700)
        p.rename(retained);p.symlink_to(external,target_is_directory=True)
        check(name+'_external_alias',True,lambda:C.private_directory_record(p,case.build))
        p.unlink();retained.rename(p)
        oldguard=reviewer.code_guard;state={'calls':0,'injected':False}
        def guarded():
            oldguard();state['calls']+=1
            if state['calls']==2:
                p.rename(retained);p.mkdir(mode=0o700);state['injected']=True
        try:
            with patch.object(reviewer,'code_guard',side_effect=guarded):
                # Deliberate controlled fixture mutation; baseline separately enforces read-only review.
                check(name+'_late_same_mode_replacement',True,lambda:reviewer.verify_completed(result_path,sha(result_path),case.request_sha,case.preflight_sha))
            if not state['injected']:raise RuntimeError('terminal fixture callback not reached')
        finally:
            if state['injected']:p.rmdir();retained.rename(p)
    check('restored_completed_readonly_audit',False,case.audit)

put(OUT/'results.json',{'schema':'failed_main_prefix_independent_targeted_fixtures_v2','cases':results,
    'cases_run':len(results),'all_expectations_met':all(r['matched_expectation']for r in results),
    'actual_proof_or_prefix_read':False,'actual_preparation':False,'real_proof_tools_executed':False,
    'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False})
raise SystemExit(not all(r['matched_expectation']for r in results))
