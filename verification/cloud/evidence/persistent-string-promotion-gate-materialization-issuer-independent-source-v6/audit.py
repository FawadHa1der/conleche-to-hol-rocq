"""Independent finite source and pure-expression review; no issuer execution."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re
import shlex
import types

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-gate-materialization-issuer-independent-source-v6'
SOURCE = E / 'persistent-string-promotion-gate-materialization-root-launch-v6/issue-request.py'
OLD = E / 'persistent-string-promotion-gate-materialization-root-launch-v5/issue-request.py'
GENERATOR = E / 'persistent-string-promotion-gate-materialization-root-post-source-v6/build-source.py'
PARAMETERS = E / 'persistent-string-promotion-gate-materialization-root-post-source-v6/issuer-v6/parameters.resolved.json'
pins = {}
def read(path, expected):
    raw = path.read_bytes()
    assert len(raw) <= 16 * 2**20 and hashlib.sha256(raw).hexdigest() == expected
    pins[str(path)] = expected
    return raw
old = read(OLD, 'c2384ce7f9d089351aa90503365e0379d8b6215d34fcbf40ce1f97ec8918daba').decode()
new = read(SOURCE, 'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf').decode()
generator = read(GENERATOR, '6ddc70f9742bb83a62487e05347dd30bdd8cfffdf6bc16b5149e620fd70e2c3f')
parameters = json.loads(read(PARAMETERS, '2d7583cd5e58d4d09893ad9439190e62c12bfdf3680878c67dcb6636e18b1726'))
refs = parameters['descriptors']
cases = []
def check(name, accepted, call):
    try:
        call()
    except (ValueError, AssertionError, TypeError, KeyError) as error:
        if accepted:
            raise
        cases.append({'name': name, 'accepted': False, 'error': str(error)})
    else:
        assert accepted, name + ' unexpectedly accepted'
        cases.append({'name': name, 'accepted': True})
def good(value, message):
    assert value, message

changes = {
    'persistent-string-promotion-gate-materialization-source-v2': 'persistent-string-promotion-gate-materialization-source-v3',
    'persistent-string-promotion-gate-materialization-root-launch-v5': 'persistent-string-promotion-gate-materialization-root-launch-v6',
    'persistent-string-promotion-gate-materialization-root-source-review-v2.json': 'persistent-string-promotion-gate-materialization-root-source-review-v3.json',
    'persistent-string-promotion-final-boundary-review-root-capsule-v5.json': 'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',
    'persistent-string-promotion-final-boundary-review-v5/independent-final-boundary-review.json': 'persistent-string-promotion-final-boundary-review-v6/independent-final-boundary-review.json',
    'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json': 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',
    'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json': 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json',
    'persistent-string-promotion-gate-materialization-v5': 'persistent-string-promotion-gate-materialization-v6',
    'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json': 'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json',
    'persistent-string-promotion-gate-materialization-root-request-v5.json': 'persistent-string-promotion-gate-materialization-root-request-v6.json',
    '911b0469c703a38c0083bbbb8232dda0b8d8c4bd510cb305b033d412efd536c4': 'd8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8',
    '684118edf1a7255c7690985705607b7fedd99fa1b4924597bca9bdf467c24d82': '3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a',
    'cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d': '8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',
    '3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1': 'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',
}
before, after = ast.parse(old), ast.parse(new)
class Expected(ast.NodeTransformer):
    def visit_Constant(self, node):
        if type(node.value) is str and node.value in changes:
            node.value = changes[node.value]
        return node
check('closed14 substitution rules are the entire module AST change', True,
      lambda: good(len(changes) == 14 and ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False)
                   == ast.dump(after, include_attributes=False), 'exact AST conservation'))
expected = old
occurrences = 0
for previous, current in changes.items():
    count = old.count(previous)
    assert count == (2 if previous.endswith('gate-materialization-root-request-v5.json') else 1)
    occurrences += count
    expected = expected.replace(previous, current)
check('candidate bytes equal15 exact literal occurrences and nothing else', True,
      lambda: good(occurrences == 15 and expected == new, 'exact byte conservation'))
def definitions(tree, text):
    return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
            for node in tree.body if isinstance(node, ast.FunctionDef)}
old_functions, new_functions = definitions(before, old), definitions(after, new)
check('all three complete helper functions unchanged', True,
      lambda: good(old_functions == new_functions and set(old_functions) == {'doc', 'save', 'ref'}, 'helper conservation'))
check('all numeric bounds and field counts unchanged', True,
      lambda: good([n.value for n in ast.walk(before) if isinstance(n, ast.Constant) and type(n.value) is int]
                   == [n.value for n in ast.walk(after) if isinstance(n, ast.Constant) and type(n.value) is int], 'numeric conservation'))

# The generator module contains only imports/constants/definitions outside its main guard.
ns = {'__name__': '_independent_issuer_pure_renderer', '__file__': str(GENERATOR)}
exec(compile(generator, str(GENERATOR), 'exec', dont_inherit=True, optimize=0), ns)
rendered, render_report = ns['render_issue'](parameters, {'issue-request.py': old.encode()})
check('independent pure rendering reproduces exact candidate', True,
      lambda: good(rendered == {'issue-request.py': new.encode()} and len(render_report['literal_substitutions']) == 14,
                   'pure renderer'))
for key in ('root_request', 'command', 'writer_review', 'preparation_acceptance'):
    sample = copy.deepcopy(parameters)
    sample['descriptors'][key]['sha256'] = None
    check('renderer refuses missing required ' + key + ' hash', False,
          lambda sample=sample: ns['render_issue'](sample, {'issue-request.py': old.encode()}))
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    sample = copy.deepcopy(parameters)
    sample[key] = True
    check('renderer refuses parameter authority ' + key, False,
          lambda sample=sample: ns['render_issue'](sample, {'issue-request.py': old.encode()}))
sample = copy.deepcopy(parameters)
sample['descriptors']['preparation_acceptance']['path'] = '/tmp/fictional-other-acceptance.json'
check('renderer refuses capture acceptance path substitution', False,
      lambda: ns['render_issue'](sample, {'issue-request.py': old.encode()}))

# Compile only the six pure argument statements, stopping before the first doc call.
start = next(i for i, node in enumerate(after.body) if isinstance(node, ast.Assert)
             and isinstance(node.msg, ast.Constant) and str(node.msg.value).startswith('capsule SHA,'))
stop = next(i for i, node in enumerate(after.body) if isinstance(node, ast.Assign)
            and any(isinstance(target, ast.Name) and target.id == 'request' for target in node.targets))
cli_nodes = after.body[start:stop]
assert len(cli_nodes) == 6
for node in ast.walk(ast.Module(body=cli_nodes, type_ignores=[])):
    if isinstance(node, ast.Call):
        assert (isinstance(node.func, ast.Name) and node.func.id in ('len', 'all', 'int')) or (
            isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name)
            and node.func.value.id == 're' and node.func.attr == 'fullmatch')
cli = compile(ast.Module(body=copy.deepcopy(cli_nodes), type_ignores=[]), '<pure issuer argv assertions>', 'exec')
valid = ['fixture.py', 'a' * 64, 'b' * 64, 'c' * 64, '1', '1']
def arguments(argv):
    env = {'sys': types.SimpleNamespace(argv=argv), 're': re}
    exec(cli, env)
    return env['expected_count'], env['expected_bytes']
check('five late primitive arguments accept minimal positive census', True, lambda: arguments(valid))
check('exact count/byte caps accept', True, lambda: arguments([*valid[:4], '8190', str(2 * 2**30)]))
check('missing late argument refuses', False, lambda: arguments(valid[:-1]))
check('extra late argument refuses', False, lambda: arguments([*valid, 'extra']))
for index in (1, 2, 3):
    for value in ('A' * 64, 'a' * 63, 'a' * 64 + 'x'):
        sample = valid.copy()
        sample[index] = value
        check('hash argument ' + str(index) + ' malformed ' + str(len(value)), False,
              lambda sample=sample: arguments(sample))
for index in (4, 5):
    for value in ('0', '-1', '+1', '01', '1.0', 'True', ' 1', '1\n', ''):
        sample = valid.copy()
        sample[index] = value
        check('primitive decimal argument ' + str(index) + ' refuses ' + repr(value), False,
              lambda sample=sample: arguments(sample))
check('count over8190 refuses', False, lambda: arguments([*valid[:4], '8191', '1']))
check('total bytes over2GiB refuses', False, lambda: arguments([*valid[:4], '1', str(2 * 2**30 + 1)]))

# Select only the five in-memory evidence-join assertions, never the doc comprehension or stat loop.
records_assignment = next(i for i, node in enumerate(after.body) if isinstance(node, ast.Assign)
                          and any(isinstance(target, ast.Name) and target.id == 'records' for target in node.targets))
capsule_assignment = next(i for i, node in enumerate(after.body) if isinstance(node, ast.Assign)
                          and any(isinstance(target, ast.Name) and target.id == 'capsule_inputs' for target in node.targets))
joins = after.body[records_assignment + 1:capsule_assignment]
assert len(joins) == 5 and all(isinstance(node, ast.Assert) for node in joins)
assert not any(isinstance(node, ast.Call) for node in ast.walk(ast.Module(body=joins, type_ignores=[])))
joins_code = compile(ast.Module(body=copy.deepcopy(joins), type_ignores=[]), '<pure issuer metadata joins>', 'exec')
values = {'capsule': {'path': '/tmp/fictional-capsule', 'sha256': 'a' * 64},
          'independent_boundary_review': {'path': '/tmp/fictional-report', 'sha256': 'b' * 64}}
records = {
    'root_source_review': {'source_review_passed': True, 'blocking_findings': []},
    'preparation_root_acceptance': {'actual_full_preparation_accepted': True},
    'boundary_root_acceptance': {'actual_boundary_terminal_accepted': True, 'capsule': values['capsule'],
                                 'independent_boundary_review': values['independent_boundary_review']},
    'capsule': {'input_refs': {'/tmp/fictional-input': 'c' * 64}},
    'independent_boundary_review': {'actual_boundary_review_passed': True, 'blocking_findings': [],
                                    'checked_files': {'/tmp/fictional-input': 'c' * 64, '/tmp/fictional-capsule': 'a' * 64}},
}
def joins_check(sample):
    exec(joins_code, {'records': sample, 'values': values})
check('exact fictional capsule/review/acceptance joins accept', True, lambda: joins_check(records))
for record, key, value in (
    ('root_source_review', 'source_review_passed', False), ('root_source_review', 'blocking_findings', ['finding']),
    ('preparation_root_acceptance', 'actual_full_preparation_accepted', False),
    ('boundary_root_acceptance', 'actual_boundary_terminal_accepted', False),
    ('boundary_root_acceptance', 'capsule', values['independent_boundary_review']),
    ('boundary_root_acceptance', 'independent_boundary_review', values['capsule']),
    ('independent_boundary_review', 'actual_boundary_review_passed', False),
    ('independent_boundary_review', 'blocking_findings', ['finding']),
    ('independent_boundary_review', 'checked_files', {}),
):
    sample = copy.deepcopy(records)
    sample[record][key] = value
    check('join refuses ' + record + '.' + key, False, lambda sample=sample: joins_check(sample))

command_ref = refs['command']
command = json.loads(read(Path(command_ref['path']), command_ref['sha256']))
root_request_ref = refs['root_request']
request = json.loads(read(Path(root_request_ref['path']), root_request_ref['sha256']))
check('writer command is inert exact nine-argument template', True,
      lambda: good(len(command['argv']) == 9 and command['argv'][-1] is None
                   and command['argv'][5] == refs['writer']['path']
                   and command['argv'][6] == command['argv'][7] == refs['writer']['sha256'], 'writer handoff'))
check('writer request retains15 fields, null issuance and false authority', True,
      lambda: good(len(request) == 15 and request['issued_utc'] is None
                   and request['proof_acceptance'] is False and request['full_port_complete'] is False, 'unissued request'))
argv_index = next(i for i, node in enumerate(after.body) if isinstance(node, ast.Assign)
                  and any(isinstance(target, ast.Name) and target.id == 'argv' for target in node.targets))
render_nodes = after.body[argv_index:argv_index + 4]
assert [type(node).__name__ for node in render_nodes] == ['Assign', 'Assert', 'Assign', 'Assign']
render_code = compile(ast.Module(body=copy.deepcopy(render_nodes), type_ignores=[]), '<pure issuer command rendering>', 'exec')
def render_command(template):
    env = {'command': copy.deepcopy(template), 'issued': {'sha256': 'd' * 64}, 'shlex': shlex, 'R': R}
    exec(render_code, env)
    assert shlex.split(env['arguments']['cmd']) == env['argv'] == [*template['argv'][:-1], 'd' * 64]
    assert env['arguments']['workdir'] == str(R) and env['arguments']['yield_time_ms'] == 1000 and env['arguments']['max_output_tokens'] == 16000
check('pure command rendering replaces only final request hash', True, lambda: render_command(command))
sample = copy.deepcopy(command)
sample['argv'][-1] = 'e' * 64
check('command rendering refuses prefilled request argument', False, lambda: render_command(sample))
sample = copy.deepcopy(command)
sample['argv'].append(None)
check('command rendering refuses wrong argument count', False, lambda: render_command(sample))

result = {'schema': 'persistent_string_promotion_gate_materialization_issuer_independent_source_checks_v6',
          'source': {'path': str(SOURCE), 'sha256': pins[str(SOURCE)]}, 'baseline': {'path': str(OLD), 'sha256': pins[str(OLD)]},
          'checked_files': dict(sorted(pins.items())), 'total': len(cases),
          'positive': sum(case['accepted'] for case in cases), 'refusal': sum(not case['accepted'] for case in cases),
          'cases': cases, 'closed_substitution_rules': 14, 'changed_literal_occurrences': 15,
          'all_three_function_bytes_and_AST_unchanged': True, 'all_other_module_bytes_and_AST_unchanged': True,
          'author_generator_pure_render_only': True, 'candidate_top_level_executed': False,
          'issuer_helpers_called': False, 'runtime_payloads_or_processes_read_or_statted': False,
          'actual_request_writer_gate_or_proof_executed': False,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (H / 'results.json').open('xb') as stream:
    stream.write((json.dumps(result, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({key: value for key, value in result.items() if key not in ('cases', 'checked_files')}, sort_keys=True))
