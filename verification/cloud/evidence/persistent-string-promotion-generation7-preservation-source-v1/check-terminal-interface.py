"""Pure evaluation of the conserved validator against retained tool metadata."""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
import shlex
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
E = ROOT / 'verification/cloud/evidence'
H = E / 'persistent-string-promotion-generation7-preservation-source-v1'
checked = {}


def read(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    checked[str(path)] = expected
    return raw


source = read(E / 'persistent-string-promotion-generation6-preservation-source-v1/worker.py',
              'c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode()
collection = json.loads(read(E / 'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json',
                             '643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c'))
template = json.loads(read(E / 'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json',
                           'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'))
tree = ast.parse(source)
names = {'require', 'canon', 'same', 'strict_json', 'integer', 'utc', 'no_acceptance', 'validate_failed_collection'}
nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in names]
assert len(nodes) == len(names)
order = next(n.value.func.value.value.split() for n in tree.body if isinstance(n, ast.Assign)
             and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'OUTCOME_ORDER')
scope = {'json': json, 'math': math, 're': re, 'datetime': datetime, 'shlex': shlex, 'ROOT': ROOT, 'OUTCOME_ORDER': order}
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<pure-conserved-terminal-validator>', 'exec', dont_inherit=True, optimize=0), scope)
chunks = ['9c7cf9', '945b4f', '9a35e0', 'e98a5f', 'd92acb']
output = ''.join(call['tool_result']['output'] for call in [collection['start'], *collection['collections']])
outcome = scope['strict_json'](output)
argv = list(template['argv'])
assert len(argv) == 9 and argv[-1] is None and argv[-2] == outcome['root_gate_path']
argv[-1] = outcome['root_gate_sha256']
checks = []


def composed(value):
    assert value['session_id'] == 48634
    assert [call['tool_result']['chunk_id'] for call in [value['start'], *value['collections']]] == chunks
    assert outcome['schema'] == 'persistent_string_promotion_recovery_outer_outcome_v7'
    assert outcome['status'] == 'producer_failed' and type(outcome['outer_exit_code']) is int
    assert outcome['outer_exit_code'] == outcome['producer_exit_code'] == 1
    return scope['validate_failed_collection'](value, argv, outcome)


def check(name, value, accept):
    try:
        composed(value)
    except (AssertionError, RuntimeError, ValueError, KeyError, TypeError):
        assert not accept, name
    else:
        assert accept, name
    checks.append({'name': name, 'accepted': accept})


check('all five actual returns with untimed start and timed polls validate through unchanged helper', collection, True)
bad = copy.deepcopy(collection); bad['collections'].pop(0)
check('omitted empty poll refuses complete fixed vector', bad, False)
bad = copy.deepcopy(collection); bad['collections'][-1]['tool_result']['exit_code'] = 0
check('relabelled terminal success refuses', bad, False)
bad = copy.deepcopy(collection); bad['collections'][0].pop('recorded_utc')
check('untimed poll substitution refuses', bad, False)
bad = copy.deepcopy(collection); bad['session_id'] = 73700
check('prior failed session substitution refuses', bad, False)
bad = copy.deepcopy(collection); bad['collections'][-1]['tool_result']['output'] += '\n'
check('changed terminal output refuses', bad, False)
bad = copy.deepcopy(collection); bad['tool_result'] = copy.deepcopy(bad['start']['tool_result'])
check('top terminal must match last complete return', bad, False)

report = {'schema': 'persistent_string_promotion_generation7_preservation_terminal_interface_checks_v1',
          'checks_passed': len(checks), 'checks': checks, 'checked_source_and_retained_metadata': checked,
          'actual_tool_session': 48634, 'actual_chunk_vector': chunks,
          'root_gate_declared': {'path': outcome['root_gate_path'], 'sha256': outcome['root_gate_sha256']},
          'persisted_outcome_opened': False, 'native_payload_bytes_opened_or_hashed': False,
          'worker_or_launcher_executed': False, 'archive_or_inventory_created': False,
          'scope': 'Source plus existing exact tool metadata. This is no root failure disposition or actual preservation acceptance.',
          'proof_acceptance': False, 'full_port_complete': False}
with (H / 'terminal-interface-results.json').open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({k: v for k, v in report.items() if k not in ('checks', 'checked_source_and_retained_metadata')}, sort_keys=True))
