"""Adapt frozen synthetic M1 semantic cases and add M2 transport refusals."""
from pathlib import Path
import hashlib

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OLD = C / 'evidence/native-explicit-theorem-transport-source-v1/test_transport.py'
OUT = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
s = OLD.read_text()
s = s.replace("'transport_consumer.py'", "'stderr_consumer.py'")
s = s.replace("'native_explicit_theorem_run_contract_v1'", "'native_explicit_theorem_stderr_run_contract_v1'")
s = s.replace('expectedStderrSha256=', 'expectedStdoutSha256=').replace("expectedStderrBytes='0')", "expectedStdoutBytes='0', auditChannel='stderr', requiredStderrAsMessages=False)")
s = s.replace("checkedCSimpCount='0')", "checkedCSimpCount='0', auditChannel='stderr', stderrAsMessages=False)")
start = s.index('def ack(raw, contract):')
end = s.index('\n\nresults = []', start)
s = s[:start] + '''def ack(raw, contract, stdout=b''):
    return dict(schema='native_explicit_theorem_stderr_collector_ack_v1', nonce=contract['nonce'],
        runContractSha256=contract['runContractSha256'], auditChannel='stderr',
        stdoutSha256=hashlib.sha256(stdout).hexdigest(), stdoutBytes=str(len(stdout)),
        records=str(raw.count(b'\\n')), stderrSha256=hashlib.sha256(raw).hexdigest(),
        stderrBytes=str(len(raw)), producerExit='0', collected=True, complete=True)


def wire(value): return c.canonical(value) + b'\\n'


def collection(stdout, stderr, acknowledgment, ack_wire):
    def stream(raw): return dict(sha256=hashlib.sha256(raw).hexdigest(), bytes=str(len(raw)),
                                eof=True, complete=True, truncated=False)
    return dict(schema='native_explicit_theorem_stderr_collection_v1',
        nonce=acknowledgment.get('nonce', '4'*64),
        runContractSha256=acknowledgment.get('runContractSha256', '3'*64),
        ackSha256=hashlib.sha256(ack_wire).hexdigest(), ackBytes=str(len(ack_wire)),
        streams=dict(stdout=stream(stdout), stderr=stream(stderr)),
        terminal=dict(producerExit=acknowledgment.get('producerExit', '0'), exited=True,
                      collected=True, timedOut=False, resourceStopped=False, cancelled=False),
        complete=True, errors=[])
''' + s[end:]
start = s.index('def run(rows, contract, raw=None, acknowledgment=None):')
end = s.index('\n\ndef forbidden', start)
s = s[:start] + '''def run(rows, contract, raw=None, acknowledgment=None, stdout=b'',
        ack_wire=None, collection_value=None, collection_wire=None):
    if raw is None: raw = encode(rows)
    if acknowledgment is None: acknowledgment = ack(raw, contract, stdout)
    if ack_wire is None: ack_wire = wire(acknowledgment)
    if collection_wire is None:
        if collection_value is None: collection_value = collection(stdout, raw, acknowledgment, ack_wire)
        collection_wire = wire(collection_value)
    return c.validate_stream(stdout, raw, ack_wire, collection_wire, contract, m)
''' + s[end:]
s = s.replace("('stdoutBytes', '0')", "('stdoutBytes', '1')").replace("('stderrBytes', '1')", "('stderrBytes', '0')")
s = s.replace("patch.object(socket, 'socket', forbidden):", "patch.object(socket, 'socket', forbidden), patch.object(Path, 'open', forbidden):")
s = s.replace("schema='native_theorem_transport_synthetic_cases_v1'", "schema='native_theorem_stderr_M2_synthetic_cases_v1'")
extra = '''
    # M2-only supplied-byte/EOF/terminal constraints. All observations are synthetic.
    base, contract = fixture()
    raw = encode(base); a = ack(raw, contract); aw = wire(a); co = collection(b'', raw, a, aw)
    check('M2 complete stderr remains consistency only', lambda: run(base, contract), True)
    for label, out in [('single byte', b'x'), ('newline', b'\\n'), ('diagnostic', b'warning: fixture\\n'),
                       ('invalid UTF8', b'\\xff'), ('whole report in stdout', raw)]:
        check('actual stdout nonempty ' + label, lambda x=out: run(base, contract, stdout=x))
    check('actual process channels swapped', lambda: run(base, contract, raw=b'', stdout=raw))
    for doc_name, doc, keys, runner in [
        ('contract', contract, [('auditChannel', 'stdout'), ('requiredStderrAsMessages', True),
            ('requiredStderrAsMessages', 0), ('requiredStderrAsMessages', 'false'),
            ('expectedStdoutBytes', '1'), ('expectedStdoutSha256', '0'*64),
            ('schema', 'native_explicit_theorem_run_contract_v1')],
            lambda value: run(base, value, acknowledgment=a)),
        ('header', base[0], [('auditChannel', 'stdout'), ('stderrAsMessages', True),
            ('stderrAsMessages', 0), ('stderrAsMessages', 'false'),
            ('schema', 'native_explicit_theorem_audit_raw_v1')],
            lambda value: run([value] + base[1:], contract)),
        ('ACK', a, [('auditChannel', 'stdout'), ('schema', 'native_explicit_theorem_collector_ack_v1'),
            ('collected', 1), ('complete', 1), ('producerExit', '00')],
            lambda value: run(base, contract, acknowledgment=value))]:
        for key, value in keys:
            changed = copy.deepcopy(doc); changed[key] = value
            check(doc_name + ' M2 refusal ' + key + repr(value), lambda x=changed, f=runner: f(x))
    # Every closed collection field, nested stream field and terminal field is required.
    containers = [([], co), (['streams'], co['streams']), (['terminal'], co['terminal']),
                  (['streams', 'stdout'], co['streams']['stdout']),
                  (['streams', 'stderr'], co['streams']['stderr'])]
    for path, value in containers:
        for key in [*value, 'unknown']:
            changed = copy.deepcopy(co); node = changed
            for part in path: node = node[part]
            if key == 'unknown': node[key] = None
            else: del node[key]
            check('collection closed ' + '.'.join(path + [key]),
                  lambda x=changed: run(base, contract, collection_value=x))
    changes = [
        (['schema'], 'native_explicit_theorem_stderr_collection_v0'),
        (['nonce'], '0'*64), (['runContractSha256'], '0'*64),
        (['ackSha256'], '0'*64), (['ackBytes'], '0'), (['complete'], False),
        (['complete'], 1), (['errors'], ['synthetic collector error']),
        (['terminal', 'producerExit'], '1'), (['terminal', 'exited'], False),
        (['terminal', 'collected'], False), (['terminal', 'timedOut'], True),
        (['terminal', 'resourceStopped'], True), (['terminal', 'cancelled'], True),
        (['terminal', 'exited'], 1), (['terminal', 'collected'], 1),
        (['terminal', 'timedOut'], 0), (['terminal', 'resourceStopped'], 0),
        (['terminal', 'cancelled'], 0)]
    for channel in ['stdout', 'stderr']:
        for key, value in [('sha256', '0'*64), ('bytes', '999'), ('eof', False), ('complete', False),
                           ('truncated', True), ('eof', 1), ('complete', 1), ('truncated', 0)]:
            changes.append((['streams', channel, key], value))
    for path, value in changes:
        changed = copy.deepcopy(co); node = changed
        for part in path[:-1]: node = node[part]
        node[path[-1]] = value
        check('collection observation ' + '.'.join(path) + repr(value),
              lambda x=changed: run(base, contract, collection_value=x))
    for label, doc in [('ACK', a), ('collection', co)]:
        original = wire(doc)
        altered = [('missing LF', original[:-1]), ('extra LF', original + b'\\n'),
                   ('BOM', b'\\xef\\xbb\\xbf' + original), ('leading space', b' ' + original),
                   ('unknown numeric', original[:-2] + b',"unknown":0}\\n'),
                   ('overflow', original[:-2] + b',"unknown":1e999}\\n'),
                   ('duplicate schema', original[:-2] + b',"schema":"duplicate"}\\n'),
                   ('non-UTF8', b'\\xff' + original), ('truncated', original[:len(original)//2])]
        for description, changed in altered:
            if label == 'ACK':
                check(label + ' wire ' + description, lambda x=changed: run(base, contract, ack_wire=x))
            else:
                check(label + ' wire ' + description, lambda x=changed: run(base, contract, collection_wire=x))
    changed = copy.deepcopy(co); changed['streams']['stdout'], changed['streams']['stderr'] = \\
        changed['streams']['stderr'], changed['streams']['stdout']
    check('collection stream descriptors swapped', lambda: run(base, contract, collection_value=changed))
    changed_ack = copy.deepcopy(a); changed_ack['stdoutSha256'], changed_ack['stderrSha256'] = \\
        changed_ack['stderrSha256'], changed_ack['stdoutSha256']
    changed_ack['stdoutBytes'], changed_ack['stderrBytes'] = changed_ack['stderrBytes'], changed_ack['stdoutBytes']
    check('ACK synthetic stream swap', lambda: run(base, contract, acknowledgment=changed_ack))
    # The helper is not an actual collector: a fully fabricated consistent report
    # still returns every actual acceptance flag false. Authentication is external.
    check('fabricated consistent collection does not authenticate a collector', lambda: run(base, contract), True)
'''
idx = s.index('\nsummary = dict(')
s = s[:idx] + extra + s[idx:]
s = s.replace("assert value['compiled_trust_accepted'] is False and value['full_port_complete'] is False", """assert value['compiled_trust_accepted'] is False and value['full_port_complete'] is False
            assert value['actual_collection_authenticated'] is False
            assert value['effective_outer_wrapper_condition_authenticated'] is False
            assert value['audit_payload_channel'] == 'stderr'""")
(OUT / 'test_stderr_transport.py').open('x').write(s)
print(hashlib.sha256(s.encode()).hexdigest())
