"""Finite generated-source and retained-metadata tests; no target execution."""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
import shlex
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-generation6-preservation-source-v1'
RH = E / 'persistent-string-promotion-generation6-preservation-root-source-v1'
OLD = E / 'persistent-string-promotion-generation5-preservation-source-v1'
OLD_ROOT = E / 'persistent-string-promotion-generation5-preservation-root-source-v1'
checks = []
checked = {}


def raw(path, expected=None):
    need_source = path.is_relative_to(C)
    assert need_source
    value = path.read_bytes()
    digest = hashlib.sha256(value).hexdigest()
    assert expected is None or digest == expected
    checked[str(path)] = digest
    return value


def obj(path, expected=None):
    return json.loads(raw(path, expected))


def descriptor(value):
    return obj(Path(value['path']), value['sha256'])


def check(name, fn, accepted=True):
    try:
        result = fn()
        assert result is not False, name
    except (AssertionError, RuntimeError, ValueError, KeyError, TypeError):
        assert not accepted, name + ' unexpectedly refused'
    else:
        assert accepted, name + ' unexpectedly accepted'
    checks.append({'name': name, 'accepted': accepted})


generation = obj(H / 'generation.json')
parameters = obj(H / 'PARAMETERS.resolved.json')
recipe = descriptor(generation['recipe'])
source = raw(Path(generation['worker']['path']), generation['worker']['sha256']).decode()
before = raw(OLD / 'worker.py', '19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a').decode()
tree, old_tree = ast.parse(source), ast.parse(before)
defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
old_defs = {n.name: n for n in old_tree.body if isinstance(n, ast.FunctionDef)}
check('exact16 worker definitions', lambda: defs.keys() == old_defs.keys() and len(defs) == 16)
for name in defs:
    if name != 'main':
        check('unchanged worker helper ' + name,
              lambda name=name: ast.get_source_segment(source, defs[name]) == ast.get_source_segment(before, old_defs[name]))
begin, end = '    need(not DEST.exists()', "    report = {'schema':"
check('all archive creation complete readback gzip padding reinventory bytes preserved',
      lambda: before[before.index(begin):before.index(end)] == source[source.index(begin):source.index(end)])
assignments = {n.targets[0].id: n for n in tree.body if isinstance(n, ast.Assign)
               and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
pins = ast.literal_eval(assignments['PINS'].value.generators[0].iter.func.value)
controls = obj(H / 'complete-control-pins.json')
check('complete declared worker pin map', lambda: pins == controls['checked_files_declared_only'])
src = str(R / 'rocq/AguaLArenaPoolCopy0.v')
pool_sha = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
check('exact failed canonical and staged Pool5167', lambda: pins[src] == pins['/workspace/.proof-native/linux-persistent-string-promotion-v6/AguaLArenaPoolCopy0.v'] == pool_sha)
loop_sha = '9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
check('current staged and canonical Loop9b', lambda: pins[str(R / 'rocq/AguaLArenaPoolCopy0Loop.v')] == pins['/workspace/.proof-native/linux-persistent-string-promotion-v6/AguaLArenaPoolCopy0Loop.v'] == loop_sha)
check('source assignment remains literal same path', lambda: ast.get_source_segment(source, assignments['SOURCE']) == ast.get_source_segment(before, next(n for n in old_tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'SOURCE')))
extra = {recipe[key]['path']: recipe[key]['sha256'] for key in ('worker', 'loader')}
check('closed runner input union', lambda: recipe['exact_input_sha256'] == {**pins, **extra}
      and len(pins) == generation['worker_pin_count'] and len(recipe['exact_input_sha256']) == generation['runner_input_count'])
argv = recipe['runner_command_argv']; first = argv.index('--input'); output_start = argv.index('--output'); separator = argv.index('--')
check('every sorted input passed exactly once', lambda: argv[first:output_start] == [value for path in sorted(recipe['exact_input_sha256']) for value in ('--input', path)])
check('every one of four outputs passed once', lambda: argv[output_start:separator] == [value for path in recipe['expected_output_paths'] for value in ('--output', path)] and len(recipe['expected_output_paths']) == 4)
check('unchanged seven-field isolated worker command', lambda: argv[separator+1:] == recipe['worker_command_argv'] and len(recipe['worker_command_argv']) == 7 and recipe['worker_command_argv'][1:4] == ['-I','-B','-c'])
check('worker loader bytes unchanged', lambda: raw(Path(recipe['loader']['path']), recipe['loader']['sha256']) == raw(OLD / 'exact-source-dispatch-guard.py.txt', '3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'))
policy = {'lock': '/workspace/.proof-linux/proof.lock', 'reserve_bytes': 7*2**30, 'rss_cap_bytes': 2*2**30, 'sampling_seconds': 0.1, 'timeout_seconds': 600}
check('fixed600s2GiB7GiB shared proof lock policy', lambda: recipe['policy'] == policy)
check('inert recipe flags unchanged', lambda: all(recipe[k] is False for k in ['ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
check('all actual and source authorization anchors remain null', lambda: all(recipe[k] is None for k in ['actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection','root_source_review','independent_source_review']))
history = descriptor(recipe['history'])
check('exact582 complete leaders and47 controls', lambda: len(history['leaders']) == 582 and len(history['required_absent_pids']) == 47 and recipe['future_root_admission']['all_required_control_pids'] == history['required_absent_pids'] and recipe['future_root_admission']['fresh_complete_leader_scan_count'] == 582)
check('exact115new plus467prior vector', lambda: len(history['new_leaders']) == 115 and len(history['prior_leaders']) == 467 and history['leaders'] == history['prior_leaders'] + history['new_leaders'])
check('fixed new control boundary', lambda: history['new_controls'] == [132226,132228,132229,132230,132233])
check('minimum source admission unchanged9GiB2GiB disk', lambda: recipe['future_root_admission']['minimum_effective_headroom_bytes'] == 9*2**30 and recipe['future_root_admission']['minimum_disk_free_bytes'] == 2*2**30)
check('declared input and raw receipt counts', lambda: (controls['declared_command_input_count'],controls['declared_raw_evidence_count'],controls['declared_receipt_count']) == (951,574,115))
check('only source and retained metadata were opened', lambda: controls['native_payload_bytes_opened_or_hashed'] is False and all(Path(path).is_relative_to(C) for path in controls['source_and_retained_metadata_read']))

root = descriptor(parameters['root_failure_disposition'])
receipt = descriptor(root['retained_copies'][parameters['failed_receipt_declared']['path']])
result = descriptor(root['retained_copies'][parameters['failed_result_declared']['path']])
calls = [n for n in ast.walk(defs['main']) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'need']
terminal = next(n.args[0] for n in calls if any(isinstance(x, ast.Constant) and x.value == 'wrong terminal generation' for x in n.args))
timeout = next(n.args[0] for n in calls if any(isinstance(x, ast.Constant) and x.value == 'unexpected supervised wall-time failure' for x in n.args))


def predicate(expr, selected, log='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'):
    return eval(compile(ast.Expression(expr), '<pure-retained-failure-predicate>', 'eval'),
                {'receipt': selected, 'result': result, 'FAILED': Path('/fictional/receipt.json'), 'sha': lambda p: log})


check('signed actual minus15 terminal accepted', lambda: predicate(terminal, receipt))
check('exact actual timeout stop evidence accepted', lambda: predicate(timeout, receipt))
for name, mutate, expr in [
    ('outer exit1 cannot stand for inner minus15', lambda r: r.__setitem__('exit_code',1), terminal),
    ('different raw terminal status refuses', lambda r: r.__setitem__('status','command_failed'), terminal),
    ('rounded elapsed refuses', lambda r: r.__setitem__('elapsed_seconds',300.144), timeout),
    ('wrong signal refuses', lambda r: r['stop_action'][0].__setitem__('signal',9), timeout),
    ('wrong process identity refuses', lambda r: r['stop_action'][0].__setitem__('start_ticks',1), timeout),
    ('widened timeout refuses', lambda r: r['policy'].__setitem__('timeout_seconds',600), timeout),
    ('changed compile cap refuses', lambda r: r['policy'].__setitem__('rss_cap_bytes',2*2**30), timeout),
    ('changed reserve refuses', lambda r: r['policy'].__setitem__('reserve_bytes',0), timeout),
]:
    altered = copy.deepcopy(receipt); mutate(altered)
    check(name, lambda altered=altered, expr=expr: predicate(expr,altered), False)
check('nonempty diagnostic log refuses', lambda: predicate(timeout,receipt,'1'*64), False)

new_launcher = raw(Path(generation['launcher']['path']),generation['launcher']['sha256']).decode()
old_launcher = raw(OLD_ROOT/'launch.py','aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf').decode()
new_defs = {n.name:n for n in ast.parse(new_launcher).body if isinstance(n,ast.FunctionDef)}
before_defs = {n.name:n for n in ast.parse(old_launcher).body if isinstance(n,ast.FunctionDef)}
check('root launcher function set conserved',lambda:new_defs.keys()==before_defs.keys()and len(new_defs)==8)
for name in new_defs:
    if name!='main':
        check('unchanged root launcher helper '+name,lambda name=name:ast.get_source_segment(new_launcher,new_defs[name])==ast.get_source_segment(old_launcher,before_defs[name]))
template=descriptor(generation['root_command_template'])
old_template=obj(OLD_ROOT/'command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8')
check('root exact-loader string conserved',lambda:template['argv'][:5]==old_template['argv'][:5])
check('root command selects only newsource and unresolved root review',lambda:len(template['argv'])==9 and template['argv'][5:7]==[generation['launcher']['path'],generation['launcher']['sha256']] and template['argv'][-1]is None)
check('no actual target run by generator',lambda:generation['actual_worker_or_archive_executed']is False and generation['native_payload_bytes_opened_or_hashed']is False)
check('all final source flags false',lambda:generation['proof_acceptance']is False and generation['full_port_complete']is False)

report={'schema':'persistent_string_promotion_generation6_preservation_source_checks_v1','checks_passed':len(checks),'checks':checks,
        'checked_source_and_retained_metadata':checked,'runtime_payload_map_dereferenced':False,'worker_or_launcher_executed':False,
        'archive_or_inventory_created':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-test-results.json').open('x')as stream:json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in ('checks','checked_source_and_retained_metadata')},sort_keys=True))
