"""Fictional replay tests only; not a production origin/provider bypass.

The positive fixtures call the internal deterministic replay helper, with fake
process/stat bytes and synthetic HOL terms. The public consumer is tested for
refusal, and never receives a fake-origin acceptance callback. Only pure source
modules are imported. No OS adapter, process/resource scan or toolchain runs.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

CLOUD = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(CLOUD))
import hol_stage2_linux_receipt_v1 as consumer
from hol_stage2_linux_supervisor_v1 import Supervisor, POLICY, owned, table_rows
from hol_stage2_linux_runtime_contract_v1 import baseline_gate, postaudit_gate, terminal_gate, mapping_sha

RAW_CONTRACT = (CLOUD / 'evidence/hol-dynamic-stage2-linux-source-design-v1/exact-audit-contract.json').read_bytes()
DATA = consumer.contract_from_bytes(RAW_CONTRACT)
prior_source = CLOUD / 'evidence/hol-dynamic-stage2-linux-source-v1/test_stage2_audit_source.py'
tree = ast.parse(prior_source.read_text())
functions = {'atom', 'ty', 'const', 'variable', 'apply', 'abstract', 'forall', 'hx', 'state', 'fixture'}
values = {'BOOL', 'FUN', 'TVAR', 'FORALL_SCHEMA', 'FORALL_BOOL'}
selected = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in functions
            or isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id in values for t in node.targets)]
FIXTURE = {'DATA': DATA}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<frozen-synthetic-term-fixture>', 'exec'), FIXTURE)

GIB = 2 ** 30
BOOT_ID = '01234567-89ab-cdef-0123-456789abcdef'
NONCE = 'a' * 64
REQUEST_DIGEST = 'b' * 64
EXE = {'path': '/fictional/ocamlrun', 'dev': 1, 'ino': 2, 'size': 3,
       'mtime_ns': 4, 'ctime_ns': 5, 'sha256': 'd' * 64}
SUPERVISOR_EXE = {**EXE, 'path': '/fictional/python', 'ino': 3, 'sha256': 'c' * 64}
NATIVE_FILES = {'/fictional/ocamlrun': {k:v for k,v in EXE.items() if k != 'path'}}
NATIVE_FILES['/fictional/ocamlrun'].update(mode=33261, nlink=1, elf_needed=[], soname=None, root_kind='runtime')
NATIVE_MAPS = b'00001000-00002000 r-xp 00000000 00:01 2 /fictional/ocamlrun\n00003000-00004000 r-xp 00000000 00:00 0 [vdso]\n'


def native_observation(row):
    identity = {k: NATIVE_FILES['/fictional/ocamlrun'][k] for k in ('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')}
    return {'pid': row['pid'], 'start_ticks': row['start_ticks'], 'stat_before': raw_stat(row), 'stat_after': raw_stat(row),
            'maps_before_hex': NATIVE_MAPS.hex(), 'maps_after_hex': NATIVE_MAPS.hex(),
            'files': {'/fictional/ocamlrun': {'path': '/fictional/ocamlrun', 'canonical_path': '/fictional/ocamlrun',
                       'before': copy.deepcopy(identity), 'after': copy.deepcopy(identity), 'sha256': EXE['sha256']}}}



def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def jsonl(rows):
    return b''.join(encoded(row) for row in rows)


def lines(rows):
    return ('\n'.join(rows) + '\n').encode()


def memory():
    return {'host_total_bytes': 32 * GIB, 'host_available_bytes': 16 * GIB,
            'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
            'cgroups': [{'path': '/fictional', 'usage_bytes': 0,
                        'limits_bytes': {'memory.max': 32 * GIB, 'memory.high': None},
                        'events': {'oom': 0, 'oom_kill': 0}}], 'effective_headroom_bytes': 16 * GIB}


def proc(pid, ppid, state='S', status=0, rss=4096):
    return {'pid': pid, 'ppid': ppid, 'state': state, 'pgrp': pid, 'session': pid,
            'start_ticks': pid * 10, 'rss_bytes': rss, 'wait_status': status}


OUTER, HOST, BASE, PROOF, TERMINAL = proc(50, 1), proc(100, 50), proc(200, 100), proc(300, 200), proc(400, 300)


def raw_stat(row):
    fields = ['0'] * 50
    for index, value in ((0, row['state']), (1, row['ppid']), (2, row['pgrp']), (3, row['session']),
                         (19, row['start_ticks']), (21, row['rss_bytes'] // 4096), (49, row['wait_status'])):
        fields[index] = str(value)
    return str(row['pid']) + ' (fictional) ' + ' '.join(fields) + '\n'


def raw_table(rows):
    ordered = sorted(rows, key=lambda row: row['pid'])
    return {'page_size': 4096, 'listed_pids': [row['pid'] for row in ordered],
            'stats': [{'pid': row['pid'], 'raw': raw_stat(row)} for row in ordered]}


def state_log(phase, state):
    output = []
    for kind in ('TERM', 'TYPE', 'CONSTANT'):
        output.extend('\t'.join(['CLOUD_STAGE2_STATE_' + kind, phase, *row]) for row in state[kind])
    counts = [sum(row[0] == kind for row in state['TERM']) for kind in ('AXIOM', 'DEFINITION', 'REWRITE')]
    counts += [len(state['TYPE']), len(state['CONSTANT'])]
    output.append('\t'.join(['CLOUD_STAGE2_STATE_END', phase, *map(str, counts)]))
    return '\n'.join(output) + '\n'


def input_rows(inputs):
    paths = {'/': [[1, 10, 16384, None, None], '/'],
             '/fictional': [[1, 11, 16384, None, None], '/fictional'],
             '/fictional/input': [[1, 12, 32768, None, [1, 2, 3]], '/fictional/input']}
    raw = {'files': inputs, 'paths': paths, 'trees': {}}
    result = {'input_map_sha256': mapping_sha(inputs), 'terminal_observations': {
        'files_sha256': mapping_sha(inputs), 'paths_sha256': mapping_sha(paths), 'trees_sha256': mapping_sha({}),
        'file_count': 1, 'path_count': 3, 'tree_count': 0, 'scope': consumer.SNAPSHOT_SCOPE}}
    times = [(1, 2), (10.012, 10.019), (10.042, 10.049), (10.052, 10.059), (10.082, 10.089), (10.251, 10.259)]
    return [{'phase': phase, 'started_monotonic': start, 'finished_monotonic': end,
             'before': copy.deepcopy(raw), 'after': copy.deepcopy(raw), 'result': copy.deepcopy(result)}
            for phase, (start, end) in zip(consumer.INPUT_PHASES, times)]


def fixture():
    audit, before, after = FIXTURE['fixture']()
    baseline_log = state_log('BASELINE', before)
    admitted = '\t'.join(('CLOUD_STAGE2_ADMITTED', '300', NONCE, REQUEST_DIGEST)) + '\n'
    post_log = baseline_log + admitted + audit + state_log('POSTAUDIT', after)
    full_log = post_log + state_log('TERMINAL', after)
    units = ['FictionalBaselineProvider']
    binding = {'schema': 'hol_stage2_linux_runtime_binding_v1', 'cwd': '/fictional',
        'run_directory': '/fictional/run', 'evidence_directory': '/fictional/evidence',
        'command': ['/fictional/ocamlrun', '/fictional/baseline.byte'], 'environment': {},
        'inputs': {'/fictional/input': 'e' * 64}, 'runtime_executable': copy.deepcopy(EXE),
        'nonce': NONCE, 'request_digest': REQUEST_DIGEST, 'generation_started_monotonic': 0,
        'baseline_state': before, 'baseline_units': units, 'load_units': DATA['exact_load_order'],
        'audit_contract_path': '/fictional/contract.json', 'actual_origin_binding': None,
        'actual_provider_binding': None, 'independent_source_review': None, 'root_concrete_activation': None,
        'full_port_complete': False, 'proof_acceptance': False}
    observations = input_rows(binding['inputs'])
    by_phase = {row['phase']: row for row in observations}
    request = {'binding_sha256': mapping_sha(binding), 'binding': binding, 'policy': POLICY,
               'input_observations': observations[0]['result'], 'proof_acceptance': False, 'full_port_complete': False}
    protocol = {'request-digest.txt': lines([NONCE, REQUEST_DIGEST]),
                'baseline-units.txt': lines(units),
                'terminal-units.txt': lines(sorted(units + DATA['exact_load_order']))}
    roles = {'baseline': BASE, 'proof': PROOF, 'terminal': TERMINAL}
    for name, label, role in (
        ('baseline-identity.txt', 'baseline', 'baseline'), ('admission-identity.txt', 'admission', 'proof'),
        ('postaudit-ready.txt', 'postaudit-ready', 'proof'), ('terminal-identity.txt', 'terminal', 'terminal'),
        ('terminal-ready.txt', 'terminal-ready', 'terminal'), ('terminal-complete.txt', 'terminal-complete', 'terminal'),
        ('stage2-complete.txt', 'stage2-complete', 'proof'), ('baseline-complete.txt', 'baseline-complete', 'baseline')):
        row = roles[role]
        protocol[name] = lines([label, str(row['pid']), str(row['ppid']), NONCE, REQUEST_DIGEST])
    for name, role in (('baseline-child.txt', 'proof'), ('stage2-terminal-child.txt', 'terminal')):
        protocol[name] = lines([str(roles[role]['pid']), NONCE, REQUEST_DIGEST])
    for name, role in (('terminal-child-exit.txt', 'terminal'), ('stage2-child-exit.txt', 'proof')):
        protocol[name] = lines([str(roles[role]['pid']), 'exit=0', NONCE, REQUEST_DIGEST])
    for name, role in (('start.txt', 'baseline'), ('admission-ack.txt', 'proof'), ('terminal-fork-ack.txt', 'proof'),
                       ('shutdown.txt', 'terminal'), ('terminal-child-reap-ack.txt', 'terminal'), ('stage2-child-reap-ack.txt', 'proof')):
        protocol[name] = lines([NONCE, REQUEST_DIGEST, str(roles[role]['pid'])])
    assert set(protocol) == consumer.PROTOCOL_FILES
    capture = consumer.capture_template()
    capture.update(supervisor_process=HOST, supervisor_executable=SUPERVISOR_EXE, baseline_pid=200,
        preflight_monotonic=9.9, runtime_started_monotonic=10, generation_elapsed_argument=9.9,
        generation_boot_id_raw=BOOT_ID+'\n', generation_clock_sha256='f'*64,
        prelaunch_table=raw_table([OUTER, HOST]), prelaunch_free_disk_bytes=20 * GIB,
        input_observations=observations, steps=[], protocol_final_stats={}, actual_capture=True)
    for index, (name, raw) in enumerate(sorted(protocol.items())):
        stat = {'dev': 1, 'ino': 10000 + index, 'mode': 33024 if name == 'request-digest.txt' else 33152, 'nlink': 1, 'size': len(raw), 'mtime_ns': 5, 'ctime_ns': 5}
        capture['protocol_final_stats'][name] = {'before': stat, 'after': copy.deepcopy(stat), 'sha256': consumer.sha(raw)}
    request_stat = capture['protocol_final_stats']['request-digest.txt']['after']
    request_times = {'prelaunch': (9.8, 9.85), 'start.txt': (10.0195, 10.0199),
                     'admission-ack.txt': (10.0495, 10.0499), 'terminal-fork-ack.txt': (10.0595, 10.0599),
                     'shutdown.txt': (10.0895, 10.0899), 'terminal-child-reap-ack.txt': (10.1195, 10.1199),
                     'stage2-child-reap-ack.txt': (10.1795, 10.1799)}
    capture['request_digest_checks'] = {
        name: {'path': '/fictional/run/request-digest.txt', 'canonical_path': '/fictional/run/request-digest.txt',
               'before': copy.deepcopy(request_stat), 'after': copy.deepcopy(request_stat),
               'sha256': consumer.sha(protocol['request-digest.txt']), 'started_monotonic': start, 'finished_monotonic': end}
        for name, (start, end) in request_times.items()}
    engine = Supervisor(100, 200, EXE, NONCE, REQUEST_DIGEST, 9.9, memory(), 20 * GIB)
    capture['native_checks'] = {}
    journal = []; samples = []; cursor = 0; present = {'request-digest.txt', 'baseline-identity.txt', 'baseline-units.txt'}

    def step(operation, elapsed, **extra):
        row = {'index': len(capture['steps']), 'operation': operation, 'elapsed_seconds': elapsed,
               'protocol_members': {name: consumer.sha(protocol[name]) for name in sorted(present)}, **extra}
        capture['steps'].append(row)
        return row

    def collect(intent=None, published=None):
        nonlocal cursor
        journal.extend(copy.deepcopy(engine.events[cursor:])); cursor = len(engine.events)
        if intent is not None:
            checked = capture['request_digest_checks'][intent['path']]
            capture['native_checks'][intent['path']] = {
                'started_monotonic': checked['started_monotonic'], 'finished_monotonic': checked['finished_monotonic'],
                'processes': [native_observation(row) for pid,row in sorted(engine.last_table.items()) if row['state'] != 'Z']}
            journal.append({'host_action': 'exclusive_protocol_write_fsynced', 'path': intent['path'],
                            'event_sequence': intent['sequence'], 'elapsed_seconds': published})
            present.add(intent['path'])

    def sample(elapsed, workers):
        rows = [OUTER, HOST, *workers]
        subset = owned(table_rows(rows), 100, engine.known)
        images = {pid: EXE for pid, row in subset.items() if row['state'] != 'Z'}
        observations = [{'pid': pid, 'start_ticks': subset[pid]['start_ticks'], 'before': EXE,
                         'after': EXE, 'stat_after': raw_stat(subset[pid])} for pid in sorted(images)]
        step('sample', elapsed, table=raw_table(rows), executables=observations, memory=memory(), free_disk_bytes=20 * GIB)
        samples.append(engine.observe(rows, images, memory(), 20 * GIB, elapsed)); collect()

    sample(.01, [BASE])
    baseline = baseline_gate(baseline_log, before, protocol['baseline-units.txt'].decode(), units)
    step('baseline_ack', .02, write_elapsed_seconds=.021, log_prefix_bytes=len(baseline_log.encode()))
    collect(engine.acknowledge('baseline', protocol['baseline-identity.txt'].decode().splitlines(), baseline['validation_sha256'], .02), .021)
    present |= {'baseline-child.txt', 'admission-identity.txt'}
    sample(.04, [BASE, PROOF])
    step('proof_ack', .05, write_elapsed_seconds=.051, log_prefix_bytes=len(baseline_log.encode()))
    collect(engine.acknowledge('proof', protocol['admission-identity.txt'].decode().splitlines(), mapping_sha(by_phase['proof']['result']), .05), .051)
    present.add('postaudit-ready.txt')
    post = postaudit_gate(post_log, RAW_CONTRACT, before)
    step('postaudit', .06, write_elapsed_seconds=.061, log_prefix_bytes=len(post_log.encode()))
    collect(engine.audited(post['validation_sha256'], protocol['postaudit-ready.txt'].decode().splitlines(), .06), .061)
    present |= {'terminal-identity.txt', 'terminal-units.txt', 'terminal-ready.txt', 'stage2-terminal-child.txt'}
    sample(.08, [BASE, PROOF, TERMINAL])
    terminal = terminal_gate(full_log, RAW_CONTRACT, before, after, protocol['terminal-units.txt'].decode(), units, DATA['exact_load_order'])
    step('terminal_ack', .09, write_elapsed_seconds=.091, log_prefix_bytes=len(full_log.encode()))
    collect(engine.acknowledge('terminal', protocol['terminal-ready.txt'].decode().splitlines(), terminal['validation_sha256'], .09), .091)
    present.add('terminal-complete.txt')
    sample(.11, [BASE, PROOF, proc(400, 300, 'Z')])
    step('zombie', .12, role='terminal', write_elapsed_seconds=.121); collect(engine.zombie('terminal'), .121)
    present |= {'terminal-child-exit.txt', 'stage2-complete.txt'}
    sample(.14, [BASE, PROOF])
    step('reaped', .15, role='terminal'); engine.reaped_child('terminal', protocol['terminal-child-exit.txt'].decode().splitlines(), list(engine.last_table.values())); collect()
    sample(.17, [BASE, proc(300, 200, 'Z')])
    step('zombie', .18, role='proof', write_elapsed_seconds=.181); collect(engine.zombie('proof'), .181)
    present |= {'stage2-child-exit.txt', 'baseline-complete.txt'}
    sample(.20, [BASE])
    step('reaped', .21, role='proof'); engine.reaped_child('proof', protocol['stage2-child-exit.txt'].decode().splitlines(), list(engine.last_table.values())); collect()
    sample(.23, [proc(200, 100, 'Z')])
    step('zombie', .24, role='baseline', write_elapsed_seconds=None); engine.zombie('baseline'); collect()
    step('baseline_wait', .25, wait={'pid': 200, 'start_ticks': 2000, 'wait_status': 0, 'exit_code': 0})
    engine.baseline_wait(200, 0); collect()
    step('finish', .26, table=raw_table([OUTER, HOST]), memory=memory(), free_disk_bytes=20 * GIB)
    receipt = engine.finish([OUTER, HOST], memory(), 20 * GIB, .26); collect()
    capture['native_checks']['final'] = {'started_monotonic': 10.255, 'finished_monotonic': 10.259, 'processes': []}
    bundle = {'runtime/request.json': encoded(request), 'runtime/admission.json': encoded(memory()),
              'runtime/events.jsonl': jsonl(journal), 'runtime/samples.jsonl': jsonl(samples),
              'runtime/command.log': full_log.encode(), 'capture.json': encoded(capture), 'audit-contract.json': RAW_CONTRACT,
              'root-activation.json': encoded(consumer.activation_template())}
    bundle.update({'protocol/' + name: raw for name, raw in protocol.items()})
    receipt.update(baseline_validation=baseline, postaudit_validation=post, terminal_validation=terminal,
                   binding_sha256=request['binding_sha256'], evidence_files={name: consumer.sha(bundle['runtime/' + name]) for name in consumer.EVIDENCE_FILES})
    bundle['runtime/receipt.json'] = encoded(receipt)
    outer = {'schema': 'hol_stage2_linux_outer_terminal_capture_v1', 'supervisor_pid': 100,
             'supervisor_start_ticks': 1000, 'supervisor_executable': SUPERVISOR_EXE, 'parent_process': OUTER,
             'held_supervisor_stat': raw_stat(proc(100, 50, 'Z')), 'page_size': 4096, 'waited_pid': 100,
             'wait_status': 0, 'exit_code': 0, 'receipt_sha256': consumer.sha(bundle['runtime/receipt.json']),
             'capture_sha256': consumer.sha(bundle['capture.json']), 'collected_monotonic': 10.30,
             'final_table': raw_table([OUTER]), 'final_memory': memory(), 'final_free_disk_bytes': 20 * GIB,
             'generation_boot_id_raw': BOOT_ID+'\n', 'generation_clock_sha256': 'f'*64,
             'proof_acceptance': False, 'full_port_complete': False}
    bundle['outer-terminal.json'] = encoded(outer)
    return bundle, binding


def anchors(bundle):
    return {'complete_member_hashes': {name: consumer.sha(raw) for name, raw in bundle.items()},
            'request_sha256': consumer.sha(bundle['runtime/request.json']), 'receipt_sha256': consumer.sha(bundle['runtime/receipt.json']),
            'capture_sha256': consumer.sha(bundle['capture.json']), 'outer_terminal_sha256': consumer.sha(bundle['outer-terminal.json']),
            'activation_sha256': consumer.sha(bundle['root-activation.json'])}


def replay(bundle, binding):
    consumer._anchor_runtime(bundle, anchors(bundle))
    capture = consumer.decode_json(bundle['capture.json'])
    observations = consumer._input_observations(capture['input_observations'], binding['inputs'])
    engine, receipt = consumer._replay_success(bundle, consumer.decode_json(bundle['runtime/request.json']), binding,
                                              capture, observations, RAW_CONTRACT, NATIVE_FILES)
    consumer._outer(bundle['outer-terminal.json'], capture, engine, anchors(bundle), binding)
    return receipt


class RuntimeReceiptFictions(unittest.TestCase):
    def setUp(self):
        self.bundle, self.binding = fixture()

    def mutate_capture(self, change):
        capture = consumer.decode_json(self.bundle['capture.json']); change(capture)
        self.bundle['capture.json'] = encoded(capture)

    def rejected(self):
        with self.assertRaises(ValueError):
            replay(self.bundle, self.binding)

    def test_private_fictional_replay_is_not_production_readiness(self):
        receipt = replay(self.bundle, self.binding)
        self.assertEqual(receipt['status'], 'runtime_collected_not_proof_accepted')
        self.assertFalse(receipt['proof_acceptance'])
        self.assertEqual(len(receipt['samples']), 8)
        self.assertEqual(set(self.bundle), consumer.RUNTIME_MEMBERS)
        self.assertEqual(len(self.bundle), 31)

    def test_v1_without_capture_refuses_specific_gap(self):
        self.bundle.pop('capture.json')
        with self.assertRaises(consumer.CaptureGap):
            consumer._anchor_runtime(self.bundle, consumer.anchor_template())

    def test_null_external_anchors_cannot_authorize_bundle(self):
        with self.assertRaises(ValueError):
            consumer._anchor_runtime(self.bundle, consumer.anchor_template())

    def test_extra_missing_or_changed_pinned_member_rejects(self):
        pins = anchors(self.bundle)
        for mutation in ('extra', 'missing', 'changed'):
            value = dict(self.bundle)
            if mutation == 'extra': value['runtime/extra.json'] = b'{}\n'
            elif mutation == 'missing': value.pop('protocol/admission-ack.txt')
            else: value['runtime/request.json'] += b' '
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError): consumer._anchor_runtime(value, pins)

    def test_every_timeline_action_missing_duplicate_or_reordered_rejects(self):
        original = consumer.decode_json(self.bundle['capture.json'])
        for index in range(len(original['steps'])):
            for duplicate in (False, True):
                value = copy.deepcopy(original)
                if duplicate: value['steps'].insert(index, copy.deepcopy(value['steps'][index]))
                else: value['steps'].pop(index)
                self.bundle['capture.json'] = encoded(value)
                with self.subTest(index=index, duplicate=duplicate): self.rejected()

    def test_raw_table_omission_extra_child_and_pid_reuse_reject(self):
        for mutation in ('omitted_stat', 'extra_child', 'pid_reuse'):
            self.bundle, self.binding = fixture()
            def change(capture):
                sample = capture['steps'][2]
                if mutation == 'omitted_stat': sample['table']['stats'].pop()
                elif mutation == 'extra_child':
                    sample['table'] = raw_table([OUTER, HOST, BASE, PROOF, proc(500, 300)])
                else:
                    sample['table'] = raw_table([OUTER, HOST, {**BASE, 'start_ticks': 999}, PROOF])
            self.mutate_capture(change); self.rejected()

    def test_missing_changed_or_unstable_executable_evidence_rejects(self):
        for mutation in ('missing', 'changed', 'unstable'):
            self.bundle, self.binding = fixture()
            def change(capture):
                sample = capture['steps'][0]
                if mutation == 'missing': sample['executables'] = []
                elif mutation == 'changed': sample['executables'][0]['after']['sha256'] = 'f' * 64
                else: sample['executables'][0]['stat_after'] = raw_stat({**BASE, 'ppid': 999})
            self.mutate_capture(change); self.rejected()

    def test_actual_clock_gap_and_global_budget_reject(self):
        self.mutate_capture(lambda capture: capture.update(runtime_started_monotonic=7200))
        self.rejected()

    def test_ack_stale_publication_and_future_input_check_reject(self):
        self.mutate_capture(lambda capture: capture['steps'][1].update(write_elapsed_seconds=.2))
        self.rejected()
        self.bundle, self.binding = fixture()
        self.mutate_capture(lambda capture: capture['input_observations'][1].update(finished_monotonic=11))
        self.rejected()

    def test_input_bytes_alias_and_summary_mutations_reject(self):
        for mutation in ('content', 'alias', 'summary'):
            self.bundle, self.binding = fixture()
            def change(capture):
                row = capture['input_observations'][2]
                if mutation == 'content': row['after']['files']['/fictional/input'] = 'f' * 64
                elif mutation == 'alias': row['after']['paths']['/fictional/input'][1] = '/elsewhere'
                else: row['result']['terminal_observations']['path_count'] = 1
            self.mutate_capture(change); self.rejected()

    def test_premature_or_disappeared_protocol_file_reject(self):
        for mutation in ('premature', 'gone'):
            self.bundle, self.binding = fixture()
            def change(capture):
                if mutation == 'premature': capture['steps'][0]['protocol_members']['terminal-ready.txt'] = consumer.sha(self.bundle['protocol/terminal-ready.txt'])
                else: capture['steps'][2]['protocol_members'].pop('start.txt')
            self.mutate_capture(change); self.rejected()

    def test_changed_ack_and_request_digest_file_reject(self):
        for name in ('start.txt', 'request-digest.txt'):
            self.bundle, self.binding = fixture()
            self.bundle['protocol/' + name] = lines(['f' * 64, REQUEST_DIGEST, '200'] if name == 'start.txt' else [NONCE, 'f' * 64])
            self.rejected()

    def test_nonzero_baseline_wait_or_outer_wait_reject(self):
        self.mutate_capture(lambda capture: next(row for row in capture['steps'] if row['operation'] == 'baseline_wait')['wait'].update(exit_code=1, wait_status=256))
        self.rejected()
        self.bundle, self.binding = fixture()
        outer = consumer.decode_json(self.bundle['outer-terminal.json']); outer['exit_code'] = 1
        self.bundle['outer-terminal.json'] = encoded(outer); self.rejected()

    def test_final_inner_or_outer_survivor_reject(self):
        self.mutate_capture(lambda capture: capture['steps'][-1].update(table=raw_table([OUTER, HOST, proc(500, 100)])))
        self.rejected()
        self.bundle, self.binding = fixture()
        outer = consumer.decode_json(self.bundle['outer-terminal.json']); outer['final_table'] = raw_table([OUTER, proc(500, 50)])
        self.bundle['outer-terminal.json'] = encoded(outer); self.rejected()

    def test_full_term_log_state_and_extra_protocol_tail_reject(self):
        name = DATA['exact_export_quotations'][0]['name']
        old = ('[DYNAMIC RESTORE STAGE2 EXPORT] ' + name + ' ' + FIXTURE['hx'](FIXTURE['const']('T'))).encode()
        new = ('[DYNAMIC RESTORE STAGE2 EXPORT] ' + name + ' ' + FIXTURE['hx'](FIXTURE['const']('F'))).encode()
        self.bundle['runtime/command.log'] = self.bundle['runtime/command.log'].replace(old, new)
        self.rejected()
        self.bundle, self.binding = fixture()
        self.bundle['runtime/command.log'] += b'[DYNAMIC RESTORE STAGE2 UNKNOWN] x\n'
        self.rejected()

    def test_missing_or_wrong_admission_marker_reject(self):
        self.bundle['runtime/command.log'] = self.bundle['runtime/command.log'].replace(b'CLOUD_STAGE2_ADMITTED\t300', b'CLOUD_STAGE2_ADMITTED\t999')
        self.rejected()

    def test_events_samples_closed_receipt_and_file_stat_mutations_reject(self):
        for member, change in (
            ('runtime/events.jsonl', lambda raw: raw + raw.splitlines(keepends=True)[0]),
            ('runtime/samples.jsonl', lambda raw: b''.join(raw.splitlines(keepends=True)[1:])),
            ('runtime/receipt.json', lambda raw: encoded({**consumer.decode_json(raw), 'proof_acceptance': True})),
        ):
            self.bundle, self.binding = fixture(); self.bundle[member] = change(self.bundle[member]); self.rejected()
        self.bundle, self.binding = fixture()
        self.mutate_capture(lambda capture: capture['protocol_final_stats']['start.txt']['after'].update(nlink=2))
        self.rejected()

    def test_every_request_digest_check_is_required(self):
        for name in sorted(consumer.REQUEST_CHECKS):
            self.bundle, self.binding = fixture()
            self.mutate_capture(lambda capture: capture['request_digest_checks'].pop(name))
            with self.subTest(name=name): self.rejected()

    def test_request_digest_rich_identity_mutations_reject(self):
        for mutation in ('writable', 'hardlinked', 'symlink', 'newinode', 'alias', 'payload', 'late', 'stale'):
            self.bundle, self.binding = fixture()
            def change(capture):
                check = capture['request_digest_checks']['start.txt']
                if mutation in ('writable', 'hardlinked', 'symlink'):
                    field, value = {'writable': ('mode', 33152), 'hardlinked': ('nlink', 2), 'symlink': ('mode', 41472)}[mutation]
                    # Keep all rich frames mutually equal: refuse the invalid property itself.
                    for row in capture['request_digest_checks'].values():
                        row['before'][field] = value; row['after'][field] = value
                    capture['protocol_final_stats']['request-digest.txt']['before'][field] = value
                    capture['protocol_final_stats']['request-digest.txt']['after'][field] = value
                elif mutation == 'newinode': check['after']['ino'] += 1
                elif mutation == 'alias': check['canonical_path'] = '/fictional/alias'
                elif mutation == 'payload': check['sha256'] = 'f' * 64
                elif mutation == 'late': check['finished_monotonic'] = 10.022
                else: check['started_monotonic'] = 9.99
            self.mutate_capture(change)
            with self.subTest(mutation=mutation): self.rejected()

    def test_baseline_raw_wait_status_requires_integer_zero(self):
        for key in ('pid', 'start_ticks', 'wait_status', 'exit_code'):
            self.bundle, self.binding = fixture()
            capture = consumer.decode_json(self.bundle['capture.json'])
            row = next(r for r in capture['steps'] if r['operation'] == 'baseline_wait')['wait']
            row[key] = False if key in ('wait_status', 'exit_code') else float(row[key])
            self.bundle['capture.json'] = encoded(capture)
            outer = consumer.decode_json(self.bundle['outer-terminal.json'])
            outer['capture_sha256'] = consumer.sha(self.bundle['capture.json'])
            self.bundle['outer-terminal.json'] = encoded(outer)
            with self.subTest(key=key): self.rejected()

    def test_outer_wait_requires_integer_zero_and_exact_executable_types(self):
        for key in ('wait_status', 'exit_code', 'page_size', 'supervisor_pid', 'supervisor_start_ticks', 'waited_pid'):
            self.bundle, self.binding = fixture()
            outer = consumer.decode_json(self.bundle['outer-terminal.json'])
            outer[key] = False if key in ('wait_status', 'exit_code') else float(outer[key])
            self.bundle['outer-terminal.json'] = encoded(outer)
            with self.subTest(key=key): self.rejected()
        self.bundle, self.binding = fixture()
        outer = consumer.decode_json(self.bundle['outer-terminal.json'])
        outer['supervisor_executable']['dev'] = True
        self.bundle['outer-terminal.json'] = encoded(outer); self.rejected()

    def test_reconstructed_json_record_numeric_type_mutations_reject(self):
        for member, field in (('runtime/receipt.json', 'exit_code'), ('runtime/events.jsonl', 'sequence'), ('runtime/samples.jsonl', 'union_rss_bytes')):
            self.bundle, self.binding = fixture()
            if member.endswith('.jsonl'):
                rows = consumer.decode_jsonl(self.bundle[member]); row = rows[0]
                # Use a numeric field actually present in this frozen emitted record.
                if field not in row: field = next(k for k,v in row.items() if type(v) is int)
                row[field] = float(row[field]); self.bundle[member] = jsonl(rows)
            else:
                row = consumer.decode_json(self.bundle[member])
                if field not in row: field = 'baseline_actual_exit_code'
                if field not in row: field = next(k for k,v in row.items() if type(v) is int)
                row[field] = float(row[field]); self.bundle[member] = encoded(row)
            with self.subTest(member=member): self.rejected()

    def test_missing_native_gate_or_live_worker_refuses(self):
        for name in sorted(consumer.NATIVE_CHECKS):
            self.bundle, self.binding = fixture()
            self.mutate_capture(lambda capture: capture['native_checks'].pop(name))
            with self.subTest(name=name): self.rejected()
        self.bundle, self.binding = fixture()
        self.mutate_capture(lambda capture: capture['native_checks']['start.txt'].update(processes=[]))
        self.rejected()

    def test_native_maps_device_inode_path_and_permissions_mutations_refuse(self):
        changes = {
            'unknown_file': NATIVE_MAPS + b'00005000-00006000 r--p 00000000 00:01 8 /unapproved/lib.so\n',
            'wrong_path': NATIVE_MAPS.replace(b'/fictional/ocamlrun', b'/wrong/runtime'),
            'deleted': NATIVE_MAPS.replace(b'/fictional/ocamlrun', b'/fictional/ocamlrun (deleted)'),
            'wrong_inode': NATIVE_MAPS.replace(b'00:01 2 ', b'00:01 3 '),
            'wrong_device': NATIVE_MAPS.replace(b'00:01 2 ', b'00:02 2 '),
            'anonymous_exec': NATIVE_MAPS.replace(b'[vdso]', b'[heap]'),
            'unclassified_exec': NATIVE_MAPS.replace(b' [vdso]', b''),
            'no_code_mapping': NATIVE_MAPS.replace(b'r-xp 00000000 00:01', b'r--p 00000000 00:01'),
            'partial': NATIVE_MAPS.rstrip(b'\n'),
            'unaligned': NATIVE_MAPS.replace(b'00001000-', b'00001001-'),
            'overflow': NATIVE_MAPS.replace(b'00003000-00004000', b'10000000000000000-10000000000001000'),
            'overlap': NATIVE_MAPS + b'00001000-00002000 r--p 00000000 00:00 0\n',
        }
        for mutation, raw in changes.items():
            self.bundle, self.binding = fixture()
            def change(capture):
                row = capture['native_checks']['start.txt']['processes'][0]
                row['maps_before_hex'] = row['maps_after_hex'] = raw.hex()
            self.mutate_capture(change)
            with self.subTest(mutation=mutation): self.rejected()

    def test_native_file_and_process_observation_mutations_refuse(self):
        for mutation in ('changed_bytes', 'changed_stat', 'aliased', 'pid_reused', 'lineage', 'maps_changed', 'stale'):
            self.bundle, self.binding = fixture()
            def change(capture):
                gate = capture['native_checks']['start.txt']; row = gate['processes'][0]
                frame = row['files']['/fictional/ocamlrun']
                if mutation == 'changed_bytes': frame['sha256'] = 'f' * 64
                elif mutation == 'changed_stat': frame['after']['mtime_ns'] += 1
                elif mutation == 'aliased': frame['canonical_path'] = '/somewhere/else'
                elif mutation == 'pid_reused': row['start_ticks'] += 1
                elif mutation == 'lineage': row['stat_after'] = raw_stat({**BASE, 'ppid': 999})
                elif mutation == 'maps_changed': row['maps_after_hex'] += b'\n'.hex()
                else: gate['started_monotonic'] = 9.99
            self.mutate_capture(change)
            with self.subTest(mutation=mutation): self.rejected()

    def test_inconsistent_process_page_size_refuses(self):
        self.mutate_capture(lambda capture: capture['steps'][0]['table'].update(page_size=8192))
        self.rejected()
        self.bundle, self.binding = fixture()
        outer = consumer.decode_json(self.bundle['outer-terminal.json']); outer['page_size'] = 8192
        self.bundle['outer-terminal.json'] = encoded(outer); self.rejected()

    def test_public_consumer_rejects_fictional_root_even_when_all_bytes_pinned(self):
        # Inspect direct imports before importing the current pure binding candidate.
        tree = ast.parse((CLOUD / 'hol_stage2_linux_binding_v1.py').read_text())
        allowed = {'hashlib', 'json', 'math', 'pathlib', 're', 'shlex', 'struct', 'datetime',
                   'hol_stage2_linux_audit_v1', 'hol_stage2_linux_source_v1'}
        for node in tree.body:
            if isinstance(node, ast.ImportFrom): self.assertIn(node.module, allowed)
            elif isinstance(node, ast.Import):
                for name in node.names: self.assertIn(name.name, allowed)
        import hol_stage2_linux_binding_v1 as binding_module
        fake_provider = {name: b'{}\n' for name in binding_module.BASE_MEMBERS}
        pins = {name: consumer.sha(raw) for name, raw in fake_provider.items()}
        expected = {'binding_spec_sha256': pins['binding-spec.json'],
                    'actual_observations_sha256': pins['actual-observations.json'],
                    'provider_metadata_sha256': pins['provider-metadata.json'], 'complete_member_hashes': pins}
        with self.assertRaisesRegex(ValueError, 'fake|substituted'):
            consumer.consume_runtime(self.bundle, anchors(self.bundle), fake_provider, expected)

    def test_separate_root_activation_is_exact_and_acyclic(self):
        origin = {'inputs': {'/fictional/prior': '1'*64}, 'run_directory': '/fictional/run',
                  'exact_request_sha256': '2'*64, 'request_digest_file_sha256': '3'*64, 'nonce': NONCE,
                  'origin_binding_sha256': '4'*64, 'provider_binding_sha256': '5'*64, 'generation_clock_sha256': '6'*64}
        binding = {'run_directory': '/fictional/run', 'evidence_directory': '/fictional/evidence',
                   'independent_source_review': {'path': '/fictional/review', 'sha256': '7'*64}}
        activation = consumer.activation_template()
        for key in ('run_directory', 'exact_request_sha256', 'request_digest_file_sha256', 'nonce',
                    'origin_binding_sha256', 'provider_binding_sha256', 'generation_clock_sha256'):
            activation[key] = origin[key]
        activation.update(independent_source_review_sha256='7'*64, activation_authorized=True)
        raw = encoded(activation)
        binding['root_concrete_activation'] = {'path': '/fictional/root-activation', 'sha256': consumer.sha(raw)}
        self.assertEqual(consumer._activation(raw, binding, origin), {**origin['inputs'], '/fictional/root-activation': consumer.sha(raw)})
        for field in ('exact_request_sha256', 'request_digest_file_sha256', 'nonce', 'origin_binding_sha256',
                      'provider_binding_sha256', 'generation_clock_sha256', 'independent_source_review_sha256'):
            bad = dict(activation); bad[field] = '8'*64; changed = encoded(bad)
            altered = copy.deepcopy(binding); altered['root_concrete_activation']['sha256'] = consumer.sha(changed)
            with self.subTest(field=field):
                with self.assertRaises(ValueError): consumer._activation(changed, altered, origin)
        for path in ('/fictional/prior', '/fictional/run/approval', '/fictional/evidence/approval'):
            altered = copy.deepcopy(binding); altered['root_concrete_activation']['path'] = path
            with self.subTest(path=path):
                with self.assertRaises(ValueError): consumer._activation(raw, altered, origin)
        bad = dict(activation); bad['activation_authorized'] = False
        with self.assertRaises(ValueError): consumer._activation(encoded(bad), binding, origin)
        with self.assertRaises(ValueError): consumer._activation(encoded(consumer.activation_template()), binding, origin)

    def test_generation_boot_clock_and_prior_jobs_cannot_be_rejoined(self):
        capture = consumer.decode_json(self.bundle['capture.json'])
        observations = consumer._input_observations(capture['input_observations'], self.binding['inputs'])
        origin = {'generation_boot_id': BOOT_ID, 'generation_clock_sha256': 'f'*64,
                  'generation_binding_finished_monotonic': 0.5}
        consumer._generation_capture(capture, origin, observations)
        for field, value in (('generation_boot_id', '11111111-1111-1111-1111-111111111111'),
                             ('generation_clock_sha256', 'e'*64), ('generation_binding_finished_monotonic', 2)):
            with self.subTest(field=field):
                with self.assertRaises(ValueError): consumer._generation_capture(capture, {**origin, field:value}, observations)
        outer = consumer.decode_json(self.bundle['outer-terminal.json']); outer['generation_boot_id_raw'] = '11111111-1111-1111-1111-111111111111\n'
        self.bundle['outer-terminal.json'] = encoded(outer); self.rejected()

    def test_outer_held_zombie_retains_full_group_session_lineage(self):
        for field in ('pgrp', 'session'):
            self.bundle, self.binding = fixture()
            outer = consumer.decode_json(self.bundle['outer-terminal.json'])
            outer['held_supervisor_stat'] = raw_stat({**proc(100,50,'Z'), field:999})
            self.bundle['outer-terminal.json'] = encoded(outer)
            with self.subTest(field=field): self.rejected()

    def test_every_auxiliary_raw_stat_requires_single_complete_record(self):
        for raw in (raw_stat(BASE).rstrip('\n'), raw_stat(BASE)+'\n', raw_stat(BASE).replace('\n','\r\n')):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError): consumer._stat(raw,200,4096)

    def test_input_aliases_are_derived_and_kind_is_exact_integer(self):
        paths=copy.deepcopy(input_rows(self.binding['inputs'])[0]['before']['paths'])
        bad=copy.deepcopy(paths);bad['/fictional/input'][0][2]=32768.0
        with self.assertRaises(ValueError):consumer._input_paths(bad,self.binding['inputs'])
        bad=copy.deepcopy(paths);bad['/fictional/input'][1]='/fictional/different'
        bad['/fictional/different']=copy.deepcopy(bad['/fictional/input'])
        with self.assertRaises(ValueError):consumer._input_paths(bad,self.binding['inputs'])
        # A real two-hop alias must carry the intermediate readlink identity.
        target=copy.deepcopy(paths['/fictional/input']);target[1]='/fictional/target'
        paths['/fictional/target']=target
        paths['/fictional/input']=[[1,13,40960,'middle',[6,2,3]],'/fictional/target']
        paths['/fictional/middle']=[[1,14,40960,'target',[6,2,3]],'/fictional/target']
        consumer._input_paths(paths,self.binding['inputs'])
        for mutation in ('missing','retarget','cycle','contradictory_identity'):
            bad=copy.deepcopy(paths)
            if mutation=='missing':bad.pop('/fictional/middle')
            elif mutation=='retarget':bad['/fictional/middle'][0][3]='missing'
            elif mutation=='cycle':bad['/fictional/middle'][0][3]='input'
            else:bad['/fictional/target'][1]='/fictional/input'
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError):consumer._input_paths(bad,self.binding['inputs'])

    def test_provider_to_runtime_input_identity_boundary(self):
        rows=input_rows(self.binding['inputs']);observations=consumer._input_observations(rows,self.binding['inputs'])
        projected=copy.deepcopy(rows[0]['before']['paths'])
        origin={'inputs':self.binding['inputs'],'origin_binding_path':'/late/origin','provider_binding_path':'/late/provider',
                'request_digest_path':'/late/request','artifact_input_path_identities':projected}
        consumer._provider_identity_boundary(origin,observations)
        for mutation in ('changed_inode','missing_file','extra_path'):
            changed=copy.deepcopy(origin)
            if mutation=='changed_inode':changed['artifact_input_path_identities']['/fictional/input'][0][1]+=1
            elif mutation=='missing_file':changed['artifact_input_path_identities'].pop('/fictional/input')
            else:changed['artifact_input_path_identities']['/unrelated']=[[1,20,32768,None,[1,2,3]],'/unrelated']
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError):consumer._provider_identity_boundary(changed,observations)

    def test_duplicate_json_nonfinite_and_non_lf_reject(self):
        for raw in (b'{"a":1,"a":2}\n', b'{"a":NaN}\n', b'{"a":1e400}\n', b'{}\r\n', b'{}'):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError): consumer.decode_json(raw)


if __name__ == '__main__':
    unittest.main()
