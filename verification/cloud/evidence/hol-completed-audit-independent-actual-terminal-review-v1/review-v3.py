"""Root-authorized finite actual post-audit review; no proof/job/scan operations.

The exact peer map stays1167. This reviewer and its evidence are separate
controls. No recursive JSON discovery or original artifact-map expansion.
"""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import json
import math
import os
import stat
import sys
import traceback

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
D = E / 'hol-completed-audit-independent-actual-terminal-review-v1'
AUTH = E / 'hol-completed-audit-root-finite-actual-peer-authorization-v1.json'
AUTH_SHA = '1726f7c1a85df9df3dbdb173f62f02344fd7e7c1ba5fea3d42a888761cabf66c'
V = E / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
V_SHA = '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
CAP = E / 'hol-remaining100-completed-audit-post-capture-source-v2/capture.py'
CAP_SHA = '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'
API = CAP.parent / 'actual-peer-contract.py'
API_SHA = 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'
SUP = E / 'hol-completed-audit-actual-peer-procedure-source-v1/supplement.py'
SUP_SHA = 'c66927fc43e371011b9d881ca0968de52deed9780f273d277de74f12eaaf3659'
CAP_CLEAR = C / 'hol-remaining100-completed-audit-post-capture-root-source-review-v2.json'
CAP_CLEAR_SHA = 'cb0f30e5604b46650282973cabf6e6655f506d131fad351abdb28ef692385631'
PHASE, CHECKS = 'bootstrap', []

def need(value, label):
    if not value:
        raise ValueError(label)

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def save(name, value):
    raw = encoded(value)
    with (D / name).open('xb') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    return {'path': str(D / name), 'sha256': hashlib.sha256(raw).hexdigest()}

def ident(st):
    return {'device': st.st_dev, 'inode': st.st_ino, 'mode': st.st_mode, 'nlink': st.st_nlink,
            'size': st.st_size, 'mtime_ns': st.st_mtime_ns, 'ctime_ns': st.st_ctime_ns}

def finite_read(path, expected, retain, prior=None):
    name, leaf = str(path), Path(path)
    need(leaf.is_absolute() and str(leaf) == name and '..' not in leaf.parts, 'canonical authorized leaf')
    parents = {}
    for ancestor in reversed(leaf.parents):
        st = ancestor.lstat()
        need(stat.S_ISDIR(st.st_mode) and ancestor.resolve(strict=True) == ancestor, 'canonical ancestor')
        parents[str(ancestor)] = [st.st_dev, st.st_ino, st.st_mode, st.st_nlink]
    before = leaf.lstat(); initial = ident(before)
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= 256 * 2**20
         and leaf.resolve(strict=True) == leaf, 'canonical single-link bounded leaf')
    need(prior is None or prior == initial, 'leaf identity changed before reread: ' + name)
    fd = os.open(leaf, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    blocks, count, digest = [], 0, hashlib.sha256()
    try:
        need(ident(os.fstat(fd)) == initial, 'opened identity differs')
        while True:
            block = os.read(fd, 2**20)
            if not block:
                break
            count += len(block); need(count <= initial['size'], 'leaf grew during read')
            digest.update(block)
            if retain:
                blocks.append(block)
        need(count == initial['size'] and ident(os.fstat(fd)) == initial, 'leaf changed during read')
    finally:
        os.close(fd)
    need(ident(leaf.lstat()) == initial and digest.hexdigest() == expected, 'leaf identity/hash differs: ' + name)
    for name, previous in parents.items():
        ancestor = Path(name); st = ancestor.lstat()
        need([st.st_dev, st.st_ino, st.st_mode, st.st_nlink] == previous and ancestor.resolve(strict=True) == ancestor,
             'ancestor changed during read')
    return (b''.join(blocks) if retain else None), initial, parents

def strict(raw):
    need(type(raw) is bytes and len(raw) <= 64 * 2**20, 'selected JSON bound')
    def pairs(items):
        answer = {}
        for key, value in items:
            need(key not in answer, 'duplicate JSON key'); answer[key] = value
        return answer
    def floating(text):
        value = float(text); need(math.isfinite(value), 'nonfinite JSON float'); return value
    def reject(text):
        raise ValueError('nonfinite JSON constant: ' + text)
    return json.loads(raw, object_pairs_hook=pairs, parse_float=floating, parse_constant=reject)

def namespace(source, name):
    scope = {'__name__': name, '__file__': source[0]}
    exec(compile(source[1], source[0], 'exec', dont_inherit=True, optimize=0), scope)
    return scope

def membership(expected):
    need(type(expected) is dict and len(expected) == 3, 'exact three membership directories')
    found = {}
    for name, names in expected.items():
        directory = Path(name); before = directory.lstat()
        need(stat.S_ISDIR(before.st_mode) and directory.resolve(strict=True) == directory, 'canonical membership directory')
        with os.scandir(directory) as entries:
            entries = list(entries)
        need(sorted(entry.name for entry in entries) == names, 'membership differs: ' + name)
        rows = []
        job_root = name == '/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v3'
        for entry in entries:
            st = entry.stat(follow_symlinks=False)
            need(stat.S_ISDIR(st.st_mode) if job_root else stat.S_ISREG(st.st_mode) and st.st_nlink == 1, 'wrong membership kind')
            rows.append({'name': entry.name, 'device': st.st_dev, 'inode': st.st_ino, 'mode': st.st_mode, 'nlink': st.st_nlink})
        after = directory.lstat()
        need(ident(before) == ident(after), 'directory changed during membership observation')
        found[name] = {'directory_identity': ident(before), 'members': sorted(rows, key=lambda r: r['name'])}
    return found

def main():
    global PHASE
    need(sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize == 0 and len(sys.argv) == 2,
         'isolated unoptimized source plus exact SHA required')
    self_sha = sys.argv[1]
    _, self_identity, self_parents = finite_read(Path(__file__), self_sha, False)
    auth_raw, auth_identity, auth_parents = finite_read(AUTH, AUTH_SHA, True)
    auth = strict(auth_raw)
    need(auth['schema'] == 'hol_completed_audit_root_finite_actual_peer_authorization_v1' and auth['issuer'] == 'root'
         and auth['reviewer'] == 'hol_recovery_metadata_peer' and auth['actual_finite_metadata_review_authorized'] is True,
         'root finite authorization')
    for key in ('compiler_launch_authorized', 'proof_acceptance', 'full_port_complete', 'strict_process_scan_authorized'):
        need(auth[key] is False, 'authorization scope exceeds metadata')
    pins, refs = auth['expected_checked_files'], auth['expected_refs']
    need(type(pins) is dict and len(pins) == 1167 and len(refs) == 9, 'exact1167/nine descriptors')
    need(str(Path(__file__)) not in pins and str(AUTH) not in pins, 'separate reviewer controls')
    buffers, before, after, parents = {}, {}, {}, {}
    PHASE = 'initial finite read'
    total = 0
    for name, digest in sorted(pins.items()):
        raw, before[name], ancestors = finite_read(name, digest, True)
        total += len(raw); need(total <= 2**30, 'full peer retained byte cap')
        buffers[name] = raw
        for path, value in ancestors.items():
            need(path not in parents or parents[path] == value, 'ancestor differs between finite reads')
            parents[path] = value
    CHECKS.append('all1167-full-hashes-canonical-identities-initial')
    decoded = set()
    def document(ref):
        need(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'closed selected descriptor')
        name = ref['path']; need(pins.get(name) == ref['sha256'], 'selected document outside exact finite map')
        decoded.add(name); return strict(buffers[name])
    def selected(path, digest):
        need(pins.get(str(path)) == digest and hashlib.sha256(buffers[str(path)]).hexdigest() == digest,
             'fixed retained source differs')
        return str(path), buffers[str(path)]
    v = namespace(selected(V, V_SHA), '_independent_retained_post_v2')
    cap = namespace(selected(CAP, CAP_SHA), '_independent_capture_binding_only')
    api = namespace(selected(API, API_SHA), '_independent_closed_actual_peer')
    sup = namespace(selected(SUP, SUP_SHA), '_independent_supplement')
    same = sup['same']
    need(set(refs) == set(api['REF_KEYS']) and auth['scope'] == api['SCOPE'], 'exact peer descriptor names/scope')
    for name, ref in refs.items():
        # The fixed source_contract descriptor is Markdown, not JSON. Its full
        # bytes were already hashed in the exact1167 initial finite pass.
        if name != 'source_contract':
            document(ref)
    capsule = document(auth['capture_capsule'])
    observation = document(refs['root_evidence_observation'])
    summary = document(refs['capture_result'])
    plan = document(summary['plan']); plan_review = document(refs['capture_plan_review'])
    need(same(summary['root_plan_review'], refs['capture_plan_review']), 'actual capture root review anchor')
    need(summary['schema'] == 'hol_completed_audit_post_capture_result_v1'
         and summary['status'] == 'finite_capture_and_pure_validation_passed_pending_actual_peer', 'capture success summary')
    for key in ('original_tool_terminal_collected', 'original_parent_exit_reobserved', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
        need(summary[key] is False, 'capture summary authority')
    need(summary['helper_source'] == {'path': str(CAP), 'sha256': CAP_SHA}
         and summary['loader_source'] == {'path': str(CAP.parent / 'exact-buffer-loader.py'), 'sha256': '5dc300def1b99075e290edea71f1234244da1e1d5259e72943f9dcb53abb4bad'}
         and summary['validator'] == {'path': str(V), 'sha256': V_SHA}, 'capture exact executed source')
    cap['check_binding'](plan, plan_review, summary['plan'], summary['helper_source'], summary['loader_source'])
    need(same(plan['expected_membership'], auth['expected_membership'])
         and same(observation['directory_membership'], auth['expected_membership']), 'exact authorized memberships')
    late_capsule = copy.deepcopy(capsule); late_capsule['refs']['root_evidence_observation'] = None
    need(same(late_capsule, plan['capsule']), 'actual capsule differs from late-bound plan')
    captured = observation['input_refs']
    need(len(captured) == 1162 and captured == {**plan['input_refs'], summary['plan']['path']: summary['plan']['sha256'],
                                               refs['capture_plan_review']['path']: refs['capture_plan_review']['sha256']}, 'exact1162 capture closure')
    extras = [refs['root_evidence_observation'], auth['capture_capsule'], refs['validator_result'], refs['capture_result'], refs['capture_tool_collection']]
    need(pins == {**captured, **{r['path']: r['sha256'] for r in extras}}, 'exact1167 peer closure, no extra pins')
    need(set(observation['input_observations']) == set(captured), 'capture identity coverage')
    for name in captured:
        rows = observation['input_observations'][name]
        need(set(rows) == {'before', 'after'} and rows['before'] == rows['after'] == before[name],
             'actual input identity differs from root capture: ' + name)
    need(summary['captured_file_count'] == len(captured)
         and summary['captured_total_bytes'] == sum(len(buffers[name]) for name in captured), 'capture count/byte summary')
    need(same(summary['observation'], refs['root_evidence_observation'])
         and same(summary['validator_result'], refs['validator_result']), 'capture output descriptors')
    for clearance_ref in (refs['validator_source_review'], {'path': str(CAP_CLEAR), 'sha256': CAP_CLEAR_SHA}):
        clearance = document(clearance_ref)
        need(clearance['issuer'] == 'root' and clearance['source_review_passed'] is True and clearance['blocking_findings'] == [], 'source clearance failed')
        need(all(clearance[k] is False for k in ('execution_authorization', 'proof_acceptance', 'full_port_complete')), 'source clearance scope')
        need(all(pins.get(name) == digest for name, digest in clearance['checked_files'].items()), 'source clearance map omitted')
    CHECKS.append('root-capture-source-plan-capsule-full-map-and-identity-authentication')
    members_before = membership(auth['expected_membership'])
    CHECKS.append('initial-exact-three-memberships')
    PHASE = 'complete actual audit and capture tool provenance'
    recipe = document(capsule['refs']['recipe'])
    outcome = document(capsule['refs']['outer_outcome'])
    audit_collection = document(refs['auditor_tool_collection'])
    need(same(refs['auditor_tool_collection'], capsule['refs']['tool_collection'])
         and same(refs['auditor_report'], capsule['refs']['auditor_report']), 'peer/audit capsule anchors')
    v['validate_collection'](audit_collection, capsule['expected_outer_argv'], outcome)
    audit_history = sup['complete_tool_history'](audit_collection, capsule['expected_outer_argv'], outcome, sup['POST_SCHEMA'])
    capture_collection = document(refs['capture_tool_collection'])
    capture_argv = [recipe['python']['path'], '-I', '-B', '-c', buffers[summary['loader_source']['path']].decode('utf-8'),
                    '--plan-sha256', summary['plan']['sha256'], '--review-sha256', refs['capture_plan_review']['sha256']]
    api['validate_capture_collection'](capture_collection, capture_argv, summary, v['validate_collection'])
    capture_history = sup['complete_tool_history'](capture_collection, capture_argv, summary, sup['CAPTURE_SCHEMA'])
    need(audit_history['session_id'] == 98727 and capture_history['session_id'] == 17917, 'known actual terminal sessions')
    CHECKS.append('both-complete-real-tool-call-sequences-exact-argv-envelopes-and-exit-zero')
    PHASE = 'full retained post-V2 validator'
    retained = {name: buffers[name] for name in captured}
    retained[refs['root_evidence_observation']['path']] = buffers[refs['root_evidence_observation']['path']]
    need(len(retained) == 1163, 'exact full-validator byte slice')
    validation = v['validate'](capsule, retained)
    need(same(validation, document(refs['validator_result'])), 'reexecuted pure validator differs from captured full result')
    need(validation['auditor_resource_sample_count'] == 5277 and validation['root_disposition'] is None,
         'complete captured validator result scope')
    CHECKS.append('full-pinned-pure-post-validator-reexecuted-on-exact1163-retained-buffer-slice')
    PHASE = 'independent full106 metadata and resource metrics'
    cr = capsule['refs']
    producer_result = document(cr['producer_result']); ledger = document(cr['producer_ledger'])
    producer_plan = document(cr['producer_plan']); contract = document(cr['source_contract'])
    recovery = document(cr['recovery_certificate']); concrete = document(cr['concrete'])
    ordered = concrete['bindings']['ordered_receipt_refs']
    need(same(ordered, recovery['receipt_refs']), 'original receipt anchors differ')
    receipts, requests = [], []
    for ref in ordered:
        receipt = document(ref); attempt = Path(ref['path']).parent
        need(set(receipt['evidence_files']) == {'admission.json', 'request.json', 'command.log', 'samples.jsonl', 'final-memory.json'}, 'original complete five evidence anchors')
        for name, digest in receipt['evidence_files'].items():
            need(pins.get(str(attempt / name)) == digest, 'original raw evidence omitted from allowed closure')
        receipts.append(receipt)
        requests.append(document({'path': str(attempt / 'request.json'), 'sha256': receipt['evidence_files']['request.json']}))
    vector_check = sup['original_receipt_vector'](producer_result['commands'], producer_plan['recipe'], ordered, receipts, requests)
    lower = document(recovery['known_lower_bound'])
    need(len(lower['command_receipts']) == 8 and all(
        known['path'] == ordered[i]['path'] and known['sha256'] == ordered[i]['sha256']
        and all(same(known[k], receipts[i][k]) for k in ('command', 'leader', 'started_utc', 'finished_utc'))
        for i, known in enumerate(lower['command_receipts'])), 'immutable known8 first subset')
    resource_source = buffers[cr['resource_helper']['path']]
    resource_names = {'natural', 'finite_seconds', 'memory_headroom', 'process_identity', 'verify_resource_evidence'}
    nodes = [n for n in ast.parse(resource_source).body if isinstance(n, ast.FunctionDef) and n.name in resource_names]
    need({n.name for n in nodes} == resource_names, 'exact pure resource function selection')
    def strict_resource_line(line):
        # RetainedResources.lines yields UTF8-decoded samples.jsonl text.
        # Keep the general selected-document parser byte-only and bounded.
        need(type(line) is str, 'resource sample line must be text')
        return strict(line.encode('utf-8'))
    resources = {'Path': v['Path'], 'math': math, 'strict_json_loads': strict_resource_line}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), '<retained-five-pure-resource-functions>', 'exec'), resources)
    class RetainedResources:
        def file(self, path, expected=None):
            name = str(path); digest = expected or pins[name]
            need(pins.get(name) == digest and hashlib.sha256(buffers[name]).hexdigest() == digest, 'resource evidence bytes')
            return digest
        def json(self, path, expected=None):
            digest = self.file(path, expected); return document({'path': str(path), 'sha256': digest})
        def lines(self, path):
            name = str(path); need(name.endswith('/samples.jsonl') and name in pins, 'only explicit resource samples decoded as lines')
            return iter(buffers[name].decode('utf-8').splitlines(keepends=True))
    adapter = RetainedResources()
    counts = [resources['verify_resource_evidence'](adapter, v['Path'](ref['path']).parent, receipt)
              for ref, receipt in zip(ordered, receipts)]
    audit_receipt = document(cr['linux_job_receipt'])
    audit_samples = resources['verify_resource_evidence'](adapter, v['Path'](cr['linux_job_receipt']['path']).parent, audit_receipt)
    need(audit_samples == validation['auditor_resource_sample_count'] == 5277, 'independent audit resource count')
    metrics = {'new_resource_samples': sum(counts), 'maximum_sampled_group_rss_bytes': max(r['sampled_peak_group_rss_bytes'] for r in receipts),
               'minimum_effective_headroom_bytes': min(r['minimum_headroom_bytes'] for r in receipts), 'runtime_seconds': receipts[-1]['elapsed_seconds']}
    report = document(refs['auditor_report'])
    constants = {'scope': v['SCOPE'], 'snapshot_scope': v['SNAPSHOT_SCOPE'], 'producer_sha256': v['PRODUCER_SHA'],
                 'auditor_sha256': v['AUDITOR_SHA'], 'plan_sha256': v['PLAN_SHA'],
                 'runtime_scope': 'Pinned exact env -i/OCaml/preprocessor command chain and recorded process-group samples; not independent tracing of every exec, unsampled peak, or resource reservation.',
                 'source_scope': '100 unchanged selected sources; first96 filtered historical opens, last4 historical implicit/literal opens. No old CMI/CMO reuse for the100 new sources.'}
    report_check = sup['complete_report'](report, ledger, contract, producer_plan, cr, ordered, metrics, constants)
    need(report_check['report_fields_checked'] == 30 and vector_check['original_receipts_metadata_checked'] == 106,
         'full independent report/106 checks')
    CHECKS.append('independent-all30-report-fields-all106-row-request-command-hashes-and-known8')
    CHECKS.append('all106-plus-new-audit-raw-resource-evidence-recomputed-with-five-pinned-pure-functions')
    PHASE = 'final finite identities and memberships'
    members_after = membership(auth['expected_membership'])
    need(members_after == members_before, 'authorized memberships changed during complete review')
    for name, digest in sorted(pins.items()):
        _, after[name], current_parents = finite_read(name, digest, False, before[name])
        for path, values in current_parents.items():
            need(parents[path] == values, 'ancestor changed since initial finite read')
    need(before == after, 'finite before/after identities differ')
    for name, previous in parents.items():
        p = Path(name); st = p.lstat()
        need([st.st_dev, st.st_ino, st.st_mode, st.st_nlink] == previous and p.resolve(strict=True) == p,
             'final canonical ancestor identity differs')
    finite_read(Path(__file__), self_sha, False, self_identity)
    finite_read(AUTH, AUTH_SHA, False, auth_identity)
    CHECKS.append('all1167-final-stream-rehash-and-unchanged-canonical-identities-and-three-memberships')
    review_time = stamp()
    need(sup['timestamp'](review_time) >= max(sup['timestamp'](auth['earliest_review_utc']),
         sup['timestamp'](capture_collection['recorded_utc']), sup['timestamp'](audit_collection['recorded_utc']),
         sup['timestamp'](observation['finished_utc'])), 'review predates actual capture/terminal')
    review = {'schema': 'hol_completed_audit_independent_actual_terminal_review_v1', 'reviewer': 'hol_recovery_metadata_peer',
              'recorded_utc': review_time, 'scope': api['SCOPE'], 'actual_review_passed': True, 'blocking_findings': [],
              'checked_files': pins, **refs, 'full_report_verified': True, 'full106_receipt_anchors_verified': True,
              'complete_tool_output_verified': True, 'original_transport_gap_preserved': True,
              'original_tool_terminal_collected': False, 'original_parent_exit_reobserved': False,
              'new_audit_tool_terminal_collected': True, 'new_audit_tool_exit_code': 0,
              'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    peer_validation = api['validate_actual_peer'](review, refs, pins, auth['earliest_review_utc'])
    need(len(review) == 27, 'exact27 peer record')
    save('hash-observations.json', {'schema': 'hol_completed_audit_independent_actual_double_hash_v1',
         'initial': before, 'final': after, 'canonical_ancestors': parents,
         'proof_acceptance': False, 'full_port_complete': False})
    save('membership-observations.json', {'schema': 'hol_completed_audit_independent_actual_membership_v1',
         'before': members_before, 'after': members_after, 'proof_acceptance': False, 'full_port_complete': False})
    save('reexecuted-validator-result.json', validation)
    save('actual-check-result.json', {'schema': 'hol_completed_audit_independent_actual_checks_v1',
         'review_passed': True, 'blocking_findings': [], 'recorded_utc': review_time, 'checks': CHECKS,
         'root_authorization': {'path': str(AUTH), 'sha256': AUTH_SHA}, 'review_source': {'path': str(Path(__file__)), 'sha256': self_sha},
         'expected_peer_map_count': len(pins), 'exact_validator_buffer_count': len(retained),
         'bytes_hashed_each_pass': total, 'selected_metadata_decoded': sorted(decoded),
         'auditor_tool_history': audit_history, 'capture_tool_history': capture_history,
         'full_report': report, 'original_resource_sample_counts': counts, 'metrics': metrics,
         'new_audit_resource_samples': audit_samples, 'peer_api_result': peer_validation,
         'reused_sources': {'full_post_validator': {'path': str(V), 'sha256': V_SHA},
                            'capture_check_binding_only': {'path': str(CAP), 'sha256': CAP_SHA},
                            'closed_peer_api': {'path': str(API), 'sha256': API_SHA},
                            'independent_supplement': {'path': str(SUP), 'sha256': SUP_SHA},
                            'five_pure_resource_functions': cr['resource_helper']},
         'source_reuse_scope': 'Full pure post validator executes checked binder and selected pure guard/resource routines over retained bytes; independent supplementary metadata checks and second pure resource pass are separately recorded.',
         'proof_auditor_compiler_kernel_archive_decoder_or_current_process_resource_scan_executed': False,
         'original_artifact_map_expansion': False, 'original_tool_terminal_collected': False,
         'original_parent_exit_reobserved': False, 'compiler_launch_authorized': False,
         'proof_acceptance': False, 'full_port_complete': False})
    draft = save('actual-peer-draft.json', review)
    print(json.dumps({'passed': True, 'peer_draft': draft, 'checks': len(CHECKS), 'checked_files': len(pins),
                      'report_fields': 30, 'original_receipts': 106, 'new_audit_samples': audit_samples,
                      'proof_acceptance': False, 'full_port_complete': False}))

if __name__ == '__main__':
    try:
        main()
    except BaseException as error:
        save('failed-review-attempt3.json', {'schema': 'hol_completed_audit_independent_actual_failure_v1',
             'recorded_utc': stamp(), 'phase': PHASE, 'error': type(error).__name__ + ': ' + str(error),
             'traceback': traceback.format_exc(), 'completed_checks': CHECKS,
             'proof_acceptance': False, 'full_port_complete': False})
        raise
