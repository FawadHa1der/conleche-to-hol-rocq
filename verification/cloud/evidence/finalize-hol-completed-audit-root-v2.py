"""Root finite post-peer verification and strict absence; no proof/job launch."""
import argparse
import ast
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
AUTH = E / 'hol-completed-audit-root-finite-actual-peer-authorization-v1.json'
AUTH_SHA = '1726f7c1a85df9df3dbdb173f62f02344fd7e7c1ba5fea3d42a888761cabf66c'
PEER = C / 'hol-completed-audit-independent-actual-terminal-review-v1.json'
CAPTURE = E / 'hol-remaining100-completed-audit-post-capture-source-v2/capture.py'
CAPTURE_SHA = '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'
POST = E / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
POST_SHA = '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
API = CAPTURE.parent / 'actual-peer-contract.py'
API_SHA = 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'
GUARD = E / 'guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
OUT = E / 'hol-remaining100-completed-audit-root-finalization-v1'
DISPOSITION = C / 'hol-remaining100-completed-audit-root-terminal-disposition-v1.json'


def need(value, message):
    if not value:
        raise ValueError(message)


def bootstrap(path, expected):
    need(path.resolve(strict=True) == path, 'canonical bootstrap path')
    for parent in path.parents:
        need(stat.S_ISDIR(parent.lstat().st_mode) and parent.resolve(strict=True) == parent,
             'canonical bootstrap ancestor')
    def identity(st):
        return (st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    initial = path.lstat()
    need(stat.S_ISREG(initial.st_mode) and initial.st_nlink == 1 and initial.st_size <= 2**20,
         'bounded exclusive regular bootstrap')
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        need(identity(os.fstat(fd)) == identity(initial), 'bootstrap changed before read')
        chunks = []
        while True:
            block = os.read(fd, 2**20)
            if not block:
                break
            chunks.append(block)
            need(sum(map(len, chunks)) <= initial.st_size, 'bootstrap grew')
        need(identity(os.fstat(fd)) == identity(initial), 'bootstrap changed during read')
    finally:
        os.close(fd)
    data = b''.join(chunks)
    need(identity(path.lstat()) == identity(initial) and len(data) == initial.st_size
         and hashlib.sha256(data).hexdigest() == expected, 'bootstrap identity/hash differs')
    return data


def module(data, path):
    namespace = {'__name__': '_root_final_metadata', '__file__': str(path)}
    exec(compile(data, str(path), 'exec', dont_inherit=True, optimize=0), namespace)
    return namespace


def write(path, value):
    data = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-sha256', required=True)
    parser.add_argument('--peer-sha256', required=True)
    args = parser.parse_args()
    need(all(re.fullmatch('[0-9a-f]{64}', h) for h in (args.self_sha256, args.peer_sha256)), 'exact source/peer hashes')
    bootstrap(Path(__file__), args.self_sha256)
    capture_source = bootstrap(CAPTURE, CAPTURE_SHA)
    cap = module(capture_source, CAPTURE)
    authorization = cap['strict_json'](bootstrap(AUTH, AUTH_SHA))
    need(authorization['issuer'] == 'root' and authorization['actual_finite_metadata_review_authorized'] is True
         and authorization['expected_checked_files'].get(str(CAPTURE)) == CAPTURE_SHA,
         'fixed root finite authorization')
    need(not os.path.lexists(OUT) and not os.path.lexists(DISPOSITION), 'exclusive finalization generation')
    OUT.mkdir()
    try:
        peer_ref = {'path': str(PEER), 'sha256': args.peer_sha256}
        self_ref = {'path': str(Path(__file__)), 'sha256': args.self_sha256}
        allowed = {**authorization['expected_checked_files'], str(AUTH): AUTH_SHA,
                   str(PEER): args.peer_sha256, str(Path(__file__)): args.self_sha256}
        capture = cap['FiniteCapture'](allowed)
        for path in sorted(allowed):
            capture.read(path)
        def doc(ref):
            need(allowed.get(ref['path']) == ref['sha256'], 'selected descriptor not allowed')
            return cap['strict_json'](capture.buffers[ref['path']])
        expected = authorization['expected_refs']
        obs = doc(expected['root_evidence_observation'])
        summary = doc(expected['capture_result'])
        capsule = doc(authorization['capture_capsule'])
        refs = capsule['refs']
        peer = doc(peer_ref)
        need(peer['reviewer'] == authorization['reviewer'], 'authorized independent reviewer')
        required = dict(obs['input_refs'])
        for ref in (expected['root_evidence_observation'], authorization['capture_capsule'],
                    expected['validator_result'], expected['capture_result'], expected['capture_tool_collection']):
            need(ref['path'] not in required, 'overlapping added peer input')
            required[ref['path']] = ref['sha256']
        need(required == authorization['expected_checked_files'] and len(required) == 1167,
             'exact derived peer closure')
        for path, row in obs['input_observations'].items():
            need(row['before'] == row['after'] == capture.leaves[path], 'captured input identity changed')
        for path, h in ((POST, POST_SHA), (API, API_SHA), (GUARD, GUARD_SHA)):
            need(allowed.get(str(path)) == h, 'fixed source missing')
        post = module(capture.buffers[str(POST)], POST)
        api = module(capture.buffers[str(API)], API)
        collection = doc(expected['capture_tool_collection'])
        audit_collection = doc(expected['auditor_tool_collection'])
        earliest = max(post['utc'](value) for value in (collection['recorded_utc'], audit_collection['recorded_utc'], obs['finished_utc']))
        api['validate_actual_peer'](peer, expected, required, earliest.isoformat())
        loader = capture.buffers[summary['loader_source']['path']].decode()
        argv = ['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12', '-I', '-B', '-c',
                loader, '--plan-sha256', summary['plan']['sha256'], '--review-sha256', summary['root_plan_review']['sha256']]
        api['validate_capture_collection'](collection, argv, summary, post['validate_collection'])
        post['validate_collection'](audit_collection, capsule['expected_outer_argv'], doc(refs['outer_outcome']))
        result = doc(expected['validator_result'])
        need(result['checked_refs'] == refs and result['root_disposition'] is None
             and expected['validator_result']['sha256'] == 'a2cf6cad1f91908104ee8d43ad27fb2a245491eccb5b8380c2a77ac5e8d24ac6',
             'collected full validator result differs')
        recipe = doc(refs['recipe'])
        capture.membership(authorization['expected_membership'], recipe, refs['linux_job_receipt'])
        admission, receipt = doc(refs['auditor_admission']), doc(refs['linux_job_receipt'])
        launch, runner = doc(refs['launch_start']), doc(refs['runner_start'])
        leaders = copy.deepcopy(admission['recovery']['leaders']) + [copy.deepcopy(receipt['leader'])]
        pids = sorted(set(admission['recovery']['required_absent_pids']) | {launch['launcher_pid'], runner['runner_pid']})
        need(len(leaders) == 234 and len(pids) == 16 and receipt['leader']['pid'] == 33415
             and receipt['leader']['start_ticks'] == 1189682 and receipt['leader']['ppid'] == runner['runner_pid']
             and runner['launcher_pid'] == launch['launcher_pid'] == 33411 and runner['runner_pid'] == 33414,
             'complete post-audit process union')
        names = {'require','integer','timestamp','false_flags','leader','identity_key','parse_observation',
                 'GroupScanRefusal','parse_fresh_proc_stat','scan_groups','utc','validate_absence'}
        nodes = [node for node in ast.parse(capture.buffers[str(GUARD)]).body
                 if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in names]
        need({node.name for node in nodes} == names, 'strict scanner source closure')
        guard = {'Path': Path, 'datetime': datetime, 're': re}
        exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec'), guard)
        need(len({guard['identity_key'](row) for row in leaders}) == len(leaders)
             and len({row['pgrp'] for row in leaders}) == len(leaders), 'unique final groups')
        identities = capture.finish()
        capture.membership(authorization['expected_membership'], recipe, refs['linux_job_receipt'])
        try:
            absence = guard['scan_groups'](leaders)
        except guard['GroupScanRefusal'] as error:
            write(OUT / 'failed-post-peer-absence.json', error.report)
            raise
        raw_scan_ref = write(OUT / 'raw-post-peer-scan.json', absence)
        need(not any(row['pid'] in pids for row in absence['observations']), 'known control PID remains')
        absence.update(schema='hol_remaining100_completed_audit_root_absence_v3', leaders=leaders,
            all_known_launcher_pids=pids, source={'path': str(GUARD), 'sha256': GUARD_SHA},
            root_finalizer_source=self_ref, admitted_recovery_context=refs['auditor_admission'],
            new_receipt=refs['linux_job_receipt'], new_launcher_start=refs['launch_start'], new_runner_start=refs['runner_start'],
            new_control_identities=[launch['launcher_process_identity'], runner['runner_process_identity']],
            independent_actual_review=peer_ref, proof_acceptance=False, full_port_complete=False)
        issued = datetime.datetime.now(datetime.timezone.utc).isoformat()
        guard['validate_absence'](absence, leaders, pids, post['utc'](peer['recorded_utc']), post['utc'](issued), post['same'])
        need(absence['leaders'] == leaders and absence['all_known_launcher_pids'] == pids
             and len(absence['new_control_identities']) == 2, 'explicit full union metadata')
        absence_ref = write(OUT / 'fresh-post-peer-absence.json', absence)
        projection = {key: copy.deepcopy(absence[key]) for key in
                      ('started_utc','finished_utc','leaders','groups','observations','members','errors','disappeared')}
        projection.update(schema='persistent_string_promotion_auditor_post_peer_absence_v7',
                          issuer='root', required_absent_pids=list(pids), proof_acceptance=False, full_port_complete=False)
        need(len(projection) == 13 and projection['leaders'] == absence['leaders']
             and projection['required_absent_pids'] == absence['all_known_launcher_pids'], 'exact V7 absence projection')
        projection_ref = write(OUT / 'post-peer-absence-v7.json', projection)
        disposition = {'schema':'hol_remaining100_completed_audit_root_terminal_disposition_v1','issuer':'root',
            'recorded_utc':issued,'status':'read_only_completed_auditor_report_verified',
            'scope':'completed_remaining100_auditor_collection_only_not_compiler_admission',
            'source_contract':expected['source_contract'],'validator':summary['validator'],
            'validator_result':expected['validator_result'],'root_evidence_observation':expected['root_evidence_observation'],
            'independent_actual_review':peer_ref,'tool_collection':refs['tool_collection'],'outer_outcome':refs['outer_outcome'],
            'concrete_bindings':refs['concrete'],'root_activation':refs['activation'],'linux_job_receipt':refs['linux_job_receipt'],
            'auditor_admission':refs['auditor_admission'],'auditor_report':refs['auditor_report'],
            'recovery_certificate':refs['recovery_certificate'],'post_terminal_absence':absence_ref,
            'all_jobs_since_audit_listed':True,'later_jobs':[],
            'original_transport_gap_preserved':True,'original_tool_terminal_collected':False,
            'original_parent_exit_reobserved':False,'new_audit_tool_terminal_collected':True,'new_audit_tool_exit_code':0,
            'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
        need(len(disposition) == 29, 'closed root disposition')
        write(OUT / 'root-finalization-observation.json', {'schema':'hol_completed_audit_root_finalization_observation_v1',
            'recorded_utc':issued,'source':self_ref,'authorization':{'path':str(AUTH),'sha256':AUTH_SHA},
            'independent_actual_review':peer_ref,'input_refs':allowed,'input_observations':identities,
            'membership':authorization['expected_membership'],'fresh_absence':absence_ref,
            'raw_scan':raw_scan_ref,'post_peer_absence_v7':projection_ref,
            'all_inputs_reread_unchanged':True,'no_proof_or_archive_job_since_audit':True,
            'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
        final_ref = write(DISPOSITION, disposition)
        print(json.dumps({'disposition':final_ref,'absence':absence_ref,'v7_projection':projection_ref,
                          'leaders':len(leaders),'known_controls':len(pids),
                          'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}, sort_keys=True), flush=True)
    except BaseException as error:
        write(OUT / 'finalization-failure.json', {'schema':'hol_completed_audit_root_finalization_failure_v1',
            'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exception':type(error).__name__+': '+str(error),
            'proof_acceptance':False,'full_port_complete':False})
        raise


if __name__ == '__main__':
    main()
