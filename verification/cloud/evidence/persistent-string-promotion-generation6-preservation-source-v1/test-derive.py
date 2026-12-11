"""Owned fictional in-memory fixtures; never execute a rendered worker/launcher."""
import ast
import copy
import hashlib
import json
from pathlib import Path

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
H = E / 'persistent-string-promotion-generation6-preservation-source-v1'
OLD = E / 'persistent-string-promotion-generation5-preservation-source-v1'
OROOT = E / 'persistent-string-promotion-generation5-preservation-root-source-v1'
checks = []


def checked(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    return raw.decode()


def check(name, fn, passed=True):
    try:
        value = fn()
        assert value is not False
    except (AssertionError, ValueError, TypeError, KeyError):
        assert not passed, name + ' unexpectedly refused'
        checks.append({'name': name, 'accepted': False})
    else:
        assert passed, name + ' unexpectedly accepted'
        checks.append({'name': name, 'accepted': True})


worker = checked(OLD / 'worker.py', '19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a')
launcher = checked(OROOT / 'launch.py', 'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf')
derive_bytes = (H / 'derive-source.py').read_bytes()
scope = {'__name__': 'pure_owned_source_derivation'}
exec(compile(derive_bytes, str(H / 'derive-source.py'), 'exec', dont_inherit=True, optimize=0), scope)
pins = {scope['SOURCE']: scope['SOURCE_SHA'], scope['BUILD'] + '/AguaLArenaPoolCopy0.v': scope['SOURCE_SHA']}
history = {'actual_tool_chunks': scope['CHUNKS'], 'leaders': [{'fictional': True}],
           'required_absent_pids': [999999001], 'new_controls': [999999001]}
census = {'file_count': 12, 'directory_count_including_root': 3, 'regular_file_bytes': 97}
receipt = {'status': 'resource_stopped', 'exit_code': -15,
           'failure': 'RuntimeError: wall time cap', 'elapsed_seconds': 300.14434465199884,
           'policy': {'timeout_seconds': 300, 'rss_cap_bytes': 4 * 2**30, 'reserve_bytes': 7 * 2**30},
           'stop_action': [{'pid': 999999003, 'signal': 15, 'start_ticks': 999999004}],
           'evidence_files': {'command.log': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'}}


def render(p=pins, h=history, r=receipt, s=worker):
    return scope['derive_worker'](s, p, str(H / 'fictional-history.json'), h, census, r, 1)


new, conservation, delta = render()
check('fictional worker renders only in memory', lambda: bool(new) and bool(delta))
check('fifteen worker helpers conserved', lambda: len(conservation['unchanged_non_main_functions']) == 15)
check('eight worker assignments only', lambda: len(conservation['changed_assignments']) == 8)
check('archive byte-for-byte conservation', lambda: conservation['archive_readback_padding_and_reinventory_bytes_identical'])
check('unchanged remaining worker module AST', lambda: conservation['other_module_AST_identical'])
check('exact seven chunks in source', lambda: repr(scope['CHUNKS']) in new)
check('old session no longer in rendered source', lambda: "collection['session_id']==73700" not in new and "'outer_session': 73700" not in new)
check('current-source pin direct in fictional declaration', lambda: conservation['SOURCE_directly_in_PINS'])
check('no rendered worker execution added', lambda: len([n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef)]) == 16)
check('signed minus15 source guard retained', lambda: "receipt['exit_code']==-15" in new)
check('source flags remain false', lambda: conservation['proof_acceptance'] is False and conservation['full_port_complete'] is False)

bad = dict(pins); del bad[scope['SOURCE']]
check('missing direct current source refuses', lambda: render(p=bad), False)
bad = dict(pins); bad[scope['SOURCE']] = '1' * 64
check('future source refuses', lambda: render(p=bad), False)
bad = dict(pins); bad[scope['BUILD'] + '/AguaLArenaPoolCopy0.v'] = '1' * 64
check('staged-source substitution refuses', lambda: render(p=bad), False)
bad_h = copy.deepcopy(history); bad_h['actual_tool_chunks'].pop()
check('omitted final tool chunk refuses', lambda: render(h=bad_h), False)
for name, mutate in [
    ('outer exit cannot replace signed receipt', lambda r: r.__setitem__('exit_code', 1)),
    ('wrong receipt status refuses', lambda r: r.__setitem__('status', 'command_failed')),
    ('wrong reason refuses', lambda r: r.__setitem__('failure', 'other')),
    ('rounded elapsed refuses', lambda r: r.__setitem__('elapsed_seconds', 300.144)),
    ('changed compile timeout refuses', lambda r: r['policy'].__setitem__('timeout_seconds', 600)),
    ('changed compile RSS refuses', lambda r: r['policy'].__setitem__('rss_cap_bytes', 2 * 2**30)),
    ('changed reserve refuses', lambda r: r['policy'].__setitem__('reserve_bytes', 0)),
    ('nonempty command log refuses', lambda r: r['evidence_files'].__setitem__('command.log', '1' * 64)),
]:
    bad_r = copy.deepcopy(receipt); mutate(bad_r)
    check(name, lambda bad_r=bad_r: render(r=bad_r), False)
check('baseline literal drift refuses', lambda: render(s=worker.replace("collection['session_id']==73700", "collection['session_id']==73701")), False)

new_launcher, launcher_conservation = scope['derive_root_launcher'](launcher, history)
check('seven launcher helpers conserved', lambda: len(launcher_conservation['unchanged_non_main_functions']) == 7)
check('all eight launcher functions retained', lambda: len([n for n in ast.parse(new_launcher).body if isinstance(n, ast.FunctionDef)]) == 8)
check('old generation route removed', lambda: 'generation5' not in new_launcher)
check('new archive destination explicit', lambda: 'persistent-string-promotion-failure-v6' in new_launcher)
check('same archive execution profile', lambda: launcher_conservation['unchanged_policy'] == {'timeout_seconds': 600, 'rss_cap_bytes': 2 * 2**30, 'reserve_bytes': 7 * 2**30, 'sampling_seconds': 0.1, 'lock': '/workspace/.proof-linux/proof.lock'})
check('source-only fixture cannot authorize', lambda: launcher_conservation['proof_acceptance'] is False and launcher_conservation['full_port_complete'] is False)
check('launcher generation occurrence drift refuses', lambda: scope['derive_root_launcher'](launcher + '\n# generation5\n', history), False)

report = {'schema': 'persistent_string_promotion_generation6_preservation_derivation_fictional_tests_v1',
          'checks_passed': len(checks), 'checks': checks, 'derive_source_sha256': hashlib.sha256(derive_bytes).hexdigest(),
          'fixture_scope': 'Owned fictional metadata, source strings and AST only; rendered targets never executed or written.',
          'worker_or_launcher_executed': False, 'archive_or_inventory_created': False,
          'runtime_payload_bytes_opened_or_hashed': False, 'proof_acceptance': False, 'full_port_complete': False}
with (H / 'derivation-fictional-test-results.json').open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({k: v for k, v in report.items() if k != 'checks'}, sort_keys=True))
