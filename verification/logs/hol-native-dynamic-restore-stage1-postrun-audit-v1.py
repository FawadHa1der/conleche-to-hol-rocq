"""Post-run regular-file and structural-term audit; no proof/process/FIFO access.

This source is prepared before the proof run. It cannot manufacture a successful
receipt. The supplied receipt hash and frozen plan are mandatory. Current process
liveness remains a separate fresh root observation, never inferred from a PID.
"""
from pathlib import Path
import argparse
import fcntl
import hashlib
import json
import os
import re
import stat
import sys

ROOT = Path(__file__).resolve().parents[3]
LOGS = ROOT / 'port/verification/logs'
PLAN = LOGS / 'hol-native-dynamic-restore-stage1-postrun-audit-plan-v1.json'
PROPOSAL_SHA = '6c91cb118ad9227b5990fc6aae36c45a85520482c7262c299bb35a6cce410df9'
sys.setrecursionlimit(10000)


def opened_regular(path):
    resolved = Path(path).resolve(strict=True)
    assert stat.S_ISREG(resolved.stat().st_mode), ('not a regular file', path)
    fd = os.open(resolved, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        assert stat.S_ISREG(os.fstat(fd).st_mode), ('file changed kind', path)
        fcntl.fcntl(fd, 48, 1)  # Darwin F_NOCACHE, including large pinned objects.
        return os.fdopen(fd, 'rb')
    except BaseException:
        os.close(fd)
        raise


def raw(path):
    with opened_regular(path) as stream:
        return stream.read()


def sha(path):
    h = hashlib.sha256()
    with opened_regular(path) as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def digest(value):
    return hashlib.sha256(value).hexdigest()


def unique_object(items):
    result = {}
    for key, value in items:
        assert key not in result, ('duplicate JSON key', key)
        result[key] = value
    return result


def load(path):
    return json.loads(raw(path), object_pairs_hook=unique_object)


def lines(path):
    value = raw(path)
    assert value.endswith(b'\n'), ('unterminated metadata', path)
    return value.decode().splitlines()


class Decoder:
    """Strict native_export_term-v1 grammar; atoms are length-framed bytes."""
    def __init__(self, value):
        self.value, self.position = value, 0

    def token(self, expected):
        assert self.value[self.position:self.position + len(expected)] == expected
        self.position += len(expected)

    def atom(self):
        start = self.position
        while self.position < len(self.value) and 48 <= self.value[self.position] <= 57:
            self.position += 1
        number = self.value[start:self.position]
        assert number and number == str(int(number)).encode(), 'noncanonical length'
        self.token(b':')
        end = self.position + int(number)
        assert end <= len(self.value), 'truncated atom'
        result = self.value[self.position:end]
        self.position = end
        return result

    def ty(self):
        tag = self.value[self.position:self.position + 1]
        self.position += 1
        assert tag in (b'v', b't'), ('bad type tag', tag)
        name = self.atom()
        if tag == b'v':
            return ('v', name)
        self.token(b'[')
        arguments = []
        while self.value[self.position:self.position + 1] != b']':
            arguments.append(self.ty())
        self.token(b']')
        return ('t', name, tuple(arguments))

    def term(self):
        tag = self.value[self.position:self.position + 1]
        self.position += 1
        if tag in (b'v', b'c'):
            return (tag.decode(), self.atom(), self.ty())
        assert tag in (b'a', b'l'), ('bad term tag', tag)
        self.token(b'(')
        left = self.term()
        self.token(b')(')
        right = self.term()
        self.token(b')')
        if tag == b'l':
            assert left[0] == 'v', 'abstraction binder is not a variable'
        return (tag.decode(), left, right)


def decode(value):
    decoder = Decoder(value)
    term = decoder.term()
    assert decoder.position == len(value), 'trailing bytes'
    return term


def frees(term):
    tag, left, right = term
    if tag == 'v':
        return {(left, right)}
    if tag == 'c':
        return set()
    if tag == 'a':
        return frees(left) | frees(right)
    return frees(right) - {(left[1], left[2])}


def alpha(term, binders=()):
    tag, left, right = term
    if tag == 'v':
        key = (left, right)
        for depth, binder in enumerate(reversed(binders)):
            if binder == key:
                return ('bound', depth, right)
        return ('free', left, right)
    if tag == 'c':
        return term
    if tag == 'a':
        return ('a', alpha(left, binders), alpha(right, binders))
    return ('l', left[2], alpha(right, binders + ((left[1], left[2]),)))


def type_of(term):
    tag, left, right = term
    if tag in ('v', 'c'):
        return right
    if tag == 'l':
        return ('t', b'fun', (left[2], type_of(right)))
    function_type, argument_type = type_of(left), type_of(right)
    assert function_type[:2] == ('t', b'fun') and len(function_type[2]) == 2
    assert function_type[2][0] == argument_type, 'ill-typed application'
    return function_type[2][1]


def structural_regressions():
    # Positive and adversarial grammar/typed-binder cases, no kernel involved.
    x, y = b'v1:xt4:bool[]', b'v1:yt4:bool[]'
    xn, truth = b'v1:xt3:num[]', b'c1:Tt4:bool[]'
    keyx, keyy = (b'x', ('t', b'bool', ())), (b'y', ('t', b'bool', ()))
    closedx, closedy = b'l(' + x + b')(' + x + b')', b'l(' + y + b')(' + y + b')'
    cases = [(x, {keyx}), (truth, set()), (closedx, set()),
             (b'l(' + x + b')(' + xn + b')', {(b'x', ('t', b'num', ()))}),
             (b'a(' + x + b')(' + y + b')', {keyx, keyy}),
             (b'l(' + x + b')(l(' + y + b')(a(' + x + b')(' + y + b')))', set()),
             (b'l(' + x + b')(l(' + x + b')(' + x + b'))', set()),
             (b'v3:):xt4:bool[]', {(b'):x', ('t', b'bool', ()))})]
    for encoded, expected in cases:
        assert frees(decode(encoded)) == expected
    malformed = [x + b'junk', b'l(' + truth + b')(' + x + b')',
                 b'v2:xt4:bool[]', b'v01:xt4:bool[]', b'v1:xt4:bool[',
                 b'q1:xt4:bool[]', b'v1:xq4:bool[]']
    for encoded in malformed:
        try:
            decode(encoded)
        except (AssertionError, ValueError, IndexError):
            pass
        else:
            raise AssertionError('malformed term accepted')
    assert alpha(decode(closedx)) == alpha(decode(closedy))
    assert alpha(decode(closedx)) != alpha(decode(b'l(' + x + b')(' + y + b')'))
    assert alpha(decode(b'l(' + x + b')(' + xn + b')')) != alpha(decode(closedx))
    assert alpha(decode(b'l(' + x + b')(l(' + y + b')(' + x + b'))')) != alpha(decode(b'l(' + x + b')(l(' + y + b')(' + y + b'))'))
    assert type_of(decode(b'a(' + closedx + b')(' + truth + b')')) == ('t', b'bool', ())
    for encoded in [b'a(' + truth + b')(' + x + b')', b'a(' + closedx + b')(' + xn + b')']:
        try:
            type_of(decode(encoded))
        except AssertionError:
            pass
        else:
            raise AssertionError('ill-typed term accepted')
    return {'free_variable_cases': len(cases), 'malformed_rejections': len(malformed),
            'alpha_cases': 4, 'application_type_cases': 3}


def check_identity(identity, command):
    assert set(identity) == {'pid', 'pgid', 'start_lstart', 'command'}
    assert type(identity['pid']) is int and identity['pid'] > 0
    assert identity['pgid'] == identity['pid'] and identity['start_lstart']
    assert identity['command'] == command


def audit(args):
    assert sha(PLAN) == args.plan_sha256
    plan = load(PLAN)
    assert sha(__file__) == plan['auditor_sha256']
    for path, expected in plan['pinned_files'].items():
        assert sha(path) == expected, ('audit-plan pin', path)
    proposal_path = plan['proof_proposal']['path']
    assert sha(proposal_path) == plan['proof_proposal']['sha256'] == PROPOSAL_SHA
    proposal = load(proposal_path)
    for path, expected in proposal['pinned_files'].items():
        assert sha(path) == expected, ('proof input changed', path)
    assert sha(args.checkpoint) == args.checkpoint_sha256
    checkpoint = load(args.checkpoint)
    assert checkpoint['proposal_sha256'] == PROPOSAL_SHA
    assert checkpoint['status'] == 'native_dynamic_restore_stage1_proof_ready_pending_independent_review'
    for field in ('new_parent_retained', 'child_actual_exit_verified', 'old_parent_never_signalled',
                  'linux_parents_untouched', 'request_frame_complete', 'independent_term_audit_pending'):
        assert checkpoint[field] is True, field
    assert checkpoint['guard_stop'] is checkpoint['exception'] is None
    assert checkpoint['cleanup'] == []
    assert checkpoint['closed_exports'] == checkpoint['expected_actual_term_pairs'] == 10
    assert checkpoint['source_axioms'] == 3
    assert checkpoint['limits'] == proposal['limits'] == dict(seconds=180, group_rss_kib=1048576,
        host_free_kib=2097152, host_free_percent=20, prelaunch_free_kib=6291456)

    request_dir, old_dir, new_dir = (Path(proposal[k]) for k in ('request_directory', 'old_session_directory', 'new_session_directory'))
    request = ('\t'.join(proposal['load_objects']) + '\n').encode()
    assert len(request) == checkpoint['request_bytes'] == proposal['request_bytes'] == 880
    assert digest(request) == checkpoint['request_sha256'] == proposal['request_sha256']
    assert raw(request_dir / 'request.txt') == request
    assert checkpoint['target_log'] == str(request_dir / 'target.log')
    assert checkpoint['export_ledger'] == str(request_dir / 'export-ledger.json')
    assert checkpoint['new_session_log'] == str(new_dir / 'session.log')
    target_bytes = raw(checkpoint['target_log'])
    assert digest(target_bytes) == checkpoint['target_log_sha256']
    assert target_bytes.endswith(b'\n')
    target = target_bytes.decode()
    assert sha(checkpoint['export_ledger']) == checkpoint['export_ledger_sha256']
    ledger = load(checkpoint['export_ledger'])
    assert len(ledger) == 10 and [r['name'] for r in ledger] == proposal['expected_exports']
    expected = re.findall(r'^\[DYNAMIC RESTORE STAGE1 EXPECTED\] (\S+) ([0-9a-f]+)$', target, re.M)
    actual = re.findall(r'^\[DYNAMIC RESTORE STAGE1 EXPORT\] (\S+) ([0-9a-f]+)$', target, re.M)
    assert [n for n, _ in actual] == [n for n, _ in expected] == proposal['expected_exports']
    term_records = []
    for row, (name, expected_hex), (actual_name, actual_hex) in zip(ledger, expected, actual):
        assert row['name'] == name == actual_name
        assert row['encoding'] == 'native_export_term-v1' and row['hypotheses'] == []
        assert row['independent_term_audit_pending'] is True
        assert row['expected_hex'] == expected_hex and row['conclusion_hex'] == actual_hex
        left, right = bytes.fromhex(expected_hex), bytes.fromhex(actual_hex)
        assert left and right and left.hex() == expected_hex and right.hex() == actual_hex
        assert digest(left) == row['expected_sha256'] and digest(right) == row['conclusion_sha256']
        expected_term, actual_term = decode(left), decode(right)
        assert not frees(expected_term) and not frees(actual_term), ('free variable', name)
        assert type_of(expected_term) == type_of(actual_term) == ('t', b'bool', ())
        assert alpha(expected_term) == alpha(actual_term), ('different theorem', name)
        term_records.append(dict(name=name, expected_sha256=digest(left), conclusion_sha256=digest(right),
            byte_identical=left == right, alpha_equivalent=True, free_variables=[], conclusion_type='bool'))

    auth = load(proposal['parent_authentication']['path'])
    entries = auth['native_parents']
    assert len(entries) == 17 and len({e['identity']['pid'] for e in entries}) == 17
    identities = [e['identity'] for e in entries]
    assert checkpoint['retained_native17_before'] == identities
    old, child, new = checkpoint['old_parent_identity'], checkpoint['child_identity'], checkpoint['new_parent_identity']
    assert old == proposal['old_parent_identity'] == auth['selected_parent']
    for identity in [old, child, new]:
        check_identity(identity, old['command'])
    assert len({old['pid'], child['pid'], new['pid']}) == 3
    assert child['pid'] not in {e['pid'] for e in identities} and new['pid'] not in {e['pid'] for e in identities}
    assert checkpoint['acknowledged_identity'] == child
    assert checkpoint['new_groups'] == {str(child['pid']): child, str(new['pid']): new}
    assert lines(request_dir / 'child-identity.txt') == [str(child['pid']), str(old['pid']), 'expected_pgid=' + str(child['pid']), proposal['nonce']]
    assert lines(new_dir / 'origin.txt') == [str(child['pid']), str(new['pid']), str(new['pgid']), proposal['nonce']]
    assert lines(new_dir / 'server.pid') == [str(new['pid'])]
    assert not (new_dir / 'active.pid').exists()

    required = proposal['required_old_log_markers']
    for marker in required:
        assert target.count(marker) == 1, ('missing/duplicate success marker', marker)
    for marker in proposal['forbidden_markers']:
        assert marker not in target
    prestate = re.findall(r'^\[DYNAMIC RESTORE STAGE1 PRESTATE PASS\] source_axioms=3 definitions=(\d+) rewrites=(\d+)$', target, re.M)
    assert len(prestate) == 1
    admitted = '[NATIVE DYNAMIC RESTORE STAGE1 ADMITTED] ' + str(child['pid']) + ' ' + proposal['nonce']
    started = '[NATIVE DYNAMIC RESTORE STAGE1 SERVER STARTED] ' + str(new['pid'])
    assert target.splitlines().count(admitted) == target.splitlines().count(started) == 1
    ordered = [admitted, '[DYNAMIC RESTORE STAGE1 PRESTATE PASS]']
    for name in proposal['expected_exports']:
        ordered.extend(['[DYNAMIC RESTORE STAGE1 EXPECTED] ' + name + ' ', '[DYNAMIC RESTORE STAGE1 EXPORT] ' + name + ' '])
    ordered += ['[DYNAMIC RESTORE STAGE1 EXPORT AUDIT PASS]', started, '[NATIVE PROMISE FORCE CACHE PASS]',
                '[NATIVE PROMISE FORCE CACHE CHILD EXIT] 0', '[NATIVE PROMISE FORCE CACHE READY]']
    positions = [target.index(marker) for marker in ordered]
    assert all(a < b for a, b in zip(positions, positions[1:]))
    # No second request/exit can be silently accepted inside this exact suffix.
    assert re.findall(r'^\[NATIVE PROMISE FORCE CACHE CHILD EXIT\] (.*)$', target, re.M) == ['0']
    assert re.findall(r'^\[NATIVE DYNAMIC RESTORE STAGE1 SERVER STARTED\] (.*)$', target, re.M) == [str(new['pid'])]

    parent_metadata = []
    for entry in entries:
        directory = Path(entry['session_directory'])
        assert not (directory / 'active.pid').exists()
        assert lines(directory / 'server.pid') == [str(entry['identity']['pid'])]
        assert sha(directory / 'baseline-units.txt') == entry['baseline_sha256']
        assert len(lines(directory / 'baseline-units.txt')) == entry['baseline_units']
        for path, expected_hash in entry['current_metadata_pins'].items():
            if entry['identity'] == old and Path(path) == old_dir / 'session.log':
                current = raw(path)
                size = entry['current_session_log_bytes']
                assert checkpoint['old_log_offset'] == size
                assert digest(current[:size]) == expected_hash and current[size:] == target_bytes
            else:
                assert sha(path) == expected_hash, ('retained metadata changed', path)
        parent_metadata.append(dict(identity=entry['identity'], metadata_unchanged=True,
            selected_log_exact_append=entry['identity'] == old, current_liveness_observed=False))

    baseline = lines(new_dir / 'baseline-units.txt')
    assert baseline == checkpoint['new_baseline_units'] == proposal['expected_baseline_units']
    assert len(baseline) == len(set(baseline)) == 446 and baseline == sorted(baseline)
    assert sha(new_dir / 'baseline-units.txt') == checkpoint['baseline_sha256']
    new_log = raw(new_dir / 'session.log')
    assert len(new_log) == checkpoint['new_session_log_bytes'] and digest(new_log) == checkpoint['new_session_log_sha256']
    assert new_log.decode().splitlines() == [
        '[NATIVE DYNAMIC RESTORE STAGE1 BASELINE] units=446 nonce=' + proposal['nonce'],
        '[NATIVE DYNAMIC RESTORE STAGE1 READY]']
    parent_baseline = lines(old_dir / 'baseline-units.txt')
    assert len(parent_baseline) == len(set(parent_baseline)) == 441
    available = set(parent_baseline) - set(plan['old_uninitialized_globals'])
    loaded = []
    for record, path in zip(plan['load_order'], proposal['load_objects']):
        assert record['cmo'] == path and sha(path) == record['cmo_sha256']
        assert record['unit'] not in available
        assert set(record['required_initialized_globals']) <= available, record['unit']
        available.add(record['unit'])
        loaded.append(record['unit'])
    assert len(loaded) == 5 and sorted(set(parent_baseline) | set(loaded)) == baseline

    write, position = checkpoint['request_write_state'], 0
    assert write['offset'] == 880 and checkpoint['pipe_buf'] > 0
    for call in write['calls']:
        assert call['offset'] == position
        assert 0 <= call['count'] <= call['requested'] <= min(checkpoint['pipe_buf'], 880 - position)
        position += call['count']
    assert position == 880
    for event in write['events']:
        assert event['event'] in ['EAGAIN', 'EINTR'] and 0 <= event['offset'] < 880
    initial, samples = checkpoint['initial_host_sample'], checkpoint['samples']
    assert initial['actual_free_kib'] >= 6291456 and initial['pressure_free_percent'] >= 20
    assert samples and 0 <= checkpoint['elapsed_seconds'] <= 180
    assert all(0 <= s['seconds'] <= checkpoint['elapsed_seconds'] for s in samples)
    assert all(a['seconds'] <= b['seconds'] for a, b in zip(samples, samples[1:]))
    old_pids = {i['pid'] for i in identities}
    for sample in samples:
        processes = sample['processes']
        assert len({r['pid'] for r in processes}) == len(processes)
        assert not (old_pids & {r['pid'] for r in processes})
        assert all(r['pgid'] in [child['pgid'], new['pgid']] or r['ppid'] == child['pid'] for r in processes)
        assert sample['new_groups_rss_kib'] == sum(r['rss_kib'] for r in processes)
    peak = max(s['new_groups_rss_kib'] for s in samples)
    minimum = min([initial['actual_free_kib']] + [s['host']['actual_free_kib'] for s in samples])
    pressure = min([initial['pressure_free_percent']] + [s['host']['pressure_free_percent'] for s in samples])
    assert peak == checkpoint['peak_new_groups_rss_kib'] <= 1048576
    assert minimum == checkpoint['minimum_actual_free_kib'] >= 2097152
    assert pressure == checkpoint['minimum_pressure_free_percent'] >= 20
    # Rehash regular evidence at the end to reject changes during this audit.
    for path, expected_hash in proposal['pinned_files'].items():
        assert sha(path) == expected_hash
    assert sha(args.checkpoint) == args.checkpoint_sha256
    assert sha(checkpoint['target_log']) == checkpoint['target_log_sha256']
    assert sha(checkpoint['export_ledger']) == checkpoint['export_ledger_sha256']
    assert sha(new_dir / 'session.log') == checkpoint['new_session_log_sha256']
    return dict(status='stage1_artifacts_terms_and_recorded_endpoint_passed_fresh_liveness_not_observed',
        auditor_sha256=sha(__file__), plan_sha256=args.plan_sha256, proof_proposal_sha256=PROPOSAL_SHA,
        checkpoint_sha256=args.checkpoint_sha256, proof_input_pins=len(proposal['pinned_files']),
        ordered_theorems=term_records, pure_decoder_regressions=structural_regressions(),
        expected_quotation_provenance='Pinned export-audit HOL parse_term and emitted expected encodings; no independent HOL quotation elaboration claimed.',
        hypothesis_provenance='Empty ledger hypotheses plus pinned HOL audit hyp(th)=[] checks and success marker; hypotheses are not independently serialized.',
        source_axioms=dict(count=3, source=plan['core_axiom_source'], exact_set_runtime_check=True,
            serialized_axiom_terms_available=False, independent_reconstruction_claim=False),
        state_delta=dict(before_definitions=int(prestate[0][0]), before_rewrites=int(prestate[0][1]),
            new_definitions=2, prior_definition_conclusions_retained=True, ordered_rewrites_unchanged=True,
            provenance='Pinned before/after HOL audit and exact success marker; state lists were not serialized.'),
        load_order=loaded, baseline_units=446, selected_previous_baseline_units=441,
        retained_parent_metadata=parent_metadata, child_identity=child, new_parent_identity=new,
        own_child_exit_zero_recorded=True, old_parent_never_signalled_recorded=True,
        postrun_identity_boundary='Frozen runner reauthenticated all 17 parents and new parent before recording success; retained_after was not separately serialized.',
        current_process_liveness_observed=False, fresh_root_identity_review_still_required=True,
        request_write_state=write, elapsed_seconds=checkpoint['elapsed_seconds'],
        sampled_peak_new_groups_rss_kib=peak, sampled_minimum_actual_free_kib=minimum,
        sampled_minimum_pressure_free_percent=pressure, proof_limits=proposal['limits'],
        independent_term_audit_passed=True, automatic_checkpoint_promotion=False,
        no_compiler_HOL_objinfo_subprocess_ps_FIFO_signal=True, full_port_complete=False,
        scope=proposal['scope'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--checkpoint', required=True)
    parser.add_argument('--checkpoint-sha256', required=True)
    parser.add_argument('--output')
    args = parser.parse_args()
    result = audit(args)
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        with Path(args.output).open('x') as stream:
            stream.write(text)
    print(text, end='')


if __name__ == '__main__':
    main()
