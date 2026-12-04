"""Pinned, guarded V2 repair checks and remaining header counterexamples.

Expected fast-parser results are derived from source, without executing Lean.
"""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from contextlib import ExitStack
import ast
import copy
import fcntl
import hashlib
import io
import json
import os
import subprocess
import types
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
PINS = {
    'native_helper_artifact_contract_v2': '18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
    'native_helper_context_resolution_v1': '9cff444b94d77333f00a90c98e2c7f4a0358ce8679a6367f3a9150b63f1f485e',
    'native_helper_semantics_core_v1': '4b35fa5d405c6f8f1998c78c654c8b08c1cffc23128a7c05ea63b079fe6af9c3',
    'native_helper_setup_trace_semantics_v2': '94169fd38bb7847e40ab3dba4b8c7f2283ec608d12752eeb02b6ebd527109110',
}


def load(name):
    path = BASE / (name + '.py')
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PINS[name]
    mod = types.ModuleType(name)
    mod.__file__ = str(path)
    sys.modules[name] = mod
    exec(compile(raw, str(path), 'exec'), mod.__dict__)
    return mod


C, R, H, S = [load(name) for name in PINS]
old_script = BASE / 'evidence/native-helper-setup-trace-independent-rejection-v1/counterexamples.py'
old_bytes = old_script.read_bytes()
assert hashlib.sha256(old_bytes).hexdigest() == 'f309fe47f30cc347774beff86eb185aaa9ecc62530fa894252b76f46e9f682ef'
# Reuse only our already preserved fixture builders and guard; none of the old
# counterexample execution block runs or changes its immutable evidence.
names = {'package', 'fixture', 'forbidden', 'captions'}
nodes = [node for node in ast.parse(old_bytes).body if isinstance(node, ast.FunctionDef) and node.name in names]
assert {node.name for node in nodes} == names
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(old_script), 'exec'), globals())
ROOT = ('p', ('A', 'Root'))
fixed, counterexamples = [], []

with ExitStack() as guards:
    for target in ('subprocess.Popen', 'subprocess.run', 'subprocess.call',
                   'subprocess.check_call', 'subprocess.check_output', 'os.system',
                   'os.fork', 'os.forkpty', 'os.posix_spawn', 'os.posix_spawnp',
                   'os.kill', 'os.waitpid', 'fcntl.flock', 'fcntl.lockf',
                   'builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat',
                   'os.scandir', 'os.listdir', 'os.walk', 'os.readlink'):
        guards.enter_context(patch(target, side_effect=forbidden))
    guards.enter_context(patch.object(C, 'artifact_registry', side_effect=forbidden))

    for label, root_header, middle_header, expected in [
        ('legacy_root_through_module', 'prelude\nimport A.Middle\n',
         'module\nprelude\nimport A.Leaf\n', 3),
        ('module_root_through_legacy', 'module\nprelude\nimport A.Middle\n',
         'prelude\nimport A.Leaf\n', 2),
    ]:
        model = fixture({'A/Root.lean': root_header, 'A/Middle.lean': middle_header,
                         'A/Leaf.lean': 'module\nprelude\n'})
        actual = len(model.derive_setup(ROOT)['importArts']['A.Leaf'][0])
        assert actual == expected
        fixed.append({'case': label, 'source_required_count': expected, 'passed': True})

    sources = {'A/Root.lean': 'module\nprelude\nimport A.Leaf\n',
               'A/Leaf.lean': 'module\nprelude\n'}
    model, exe = fixture(sources), fixture(sources, executable=True)
    for family, selected, key, expected in [
        ('module', model, ROOT, ['isModule: true', 'Module.name: A.Root',
                                'Package.id?: (some Pkg)', 'Module.leanArgs: #[]']),
        ('object', model, ROOT, ['traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]']),
        ('executable', exe, ('p', 'run'), ['Module.moreLinkArgs: #[]', 'LeanExe.exeOnlyLinkArgs: #[]']),
    ]:
        trace = selected.derive_trace(family, key)
        assert all(value in captions(trace) for value in expected)
        metadata = {'schemaVersion': '2025-09-10', 'depHash': f'{trace.hash:016x}',
                    'inputs': trace.serialized_inputs(), 'outputs': selected.derive_outputs(family, key),
                    'log': [], 'synthetic': False}
        assert selected.check_trace(family, key, json.dumps(metadata).encode())['dependency_trace_semantics_match']

        def strip_values(rows):
            for row in rows:
                if row[0] in expected:
                    row[0] = row[0].split(': ', 1)[0]
                if type(row[1]) is list:
                    strip_values(row[1])

        strip_values(metadata['inputs'])
        try:
            selected.check_trace(family, key, json.dumps(metadata).encode())
        except H.SemanticError as error:
            assert str(error) == 'ordered trace input tree mismatch'
        else:
            raise AssertionError('old bare captions accepted')
        fixed.append({'case': family + '_rendered_captions', 'source_literals_present': expected,
                      'same_depHash_bare_captions_rejected': True})

    inputs = {'p': package('name="P"\n[[lean_lib]]\nname="A"\n',
                           {'A.lean': 'module\nprelude\nimport B\n'}),
              'q': package('name="Q"\n[[lean_lib]]\nname="B"\n',
                           {'B.lean': 'module\nprelude\n'}, 'STAGED/p/.lake/packages/Q')}
    try:
        S.Semantics('4.35.0', inputs, [('p', 'module', 'A')],
                    {'p': '/hypothetical/p', 'q': '/hypothetical/p/.lake/packages/Q'},
                    capabilities={'p': True, 'q': False})
    except H.SemanticError as error:
        assert 'one workspace capability' in str(error)
    else:
        raise AssertionError('mixed workspace capability accepted')
    fixed.append({'case': 'mixed_workspace_capability', 'rejected': True})

    for control in ['\v', '\f']:
        cases = [
            ('leading', control + 'module\nprelude\nimport A.Leaf\n', False, False, ['Init', 'Init']),
            ('separator', 'module' + control + 'prelude\nimport A.Leaf\n', True, False, ['Init', 'Init']),
            ('between_imports', 'module\nprelude\nimport A.Middle' + control + 'import A.Leaf\n',
             True, True, ['A.Middle']),
        ]
        for position, text, is_module, prelude, imports in cases:
            header = H.parse_header(text.encode())
            actual = {'is_module': header.is_module, 'prelude': header.prelude,
                      'imports': ['.'.join(i.name) for i in header.imports]}
            expected = {'is_module': is_module, 'prelude': prelude, 'imports': imports}
            assert actual != expected
            # The reachability-parser agreement gate also permits this mismatch.
            fixture({'A/Root.lean': text, 'A/Middle.lean': 'module\nprelude\n',
                     'A/Leaf.lean': 'module\nprelude\n'})
            counterexamples.append({'case': position + '_' + control.encode().hex(),
                                    'source_bytes_hex': text.encode().hex(), 'candidate': actual,
                                    'pinned_fast_parser_source_prediction': expected,
                                    'Semantics_constructor_accepted': True})

    text = '/-/-x-/ -/\nmodule\nprelude\nimport A.Leaf\n'
    header = H.parse_header(text.encode())
    actual = {'is_module': header.is_module, 'prelude': header.prelude,
              'imports': ['.'.join(i.name) for i in header.imports]}
    expected = {'is_module': False, 'prelude': False, 'imports': ['Init', 'Init']}
    assert actual != expected
    fixture({'A/Root.lean': text, 'A/Leaf.lean': 'module\nprelude\n'})
    counterexamples.append({'case': 'body_initial_comment_opener', 'source_bytes_hex': text.encode().hex(),
                            'candidate': actual, 'pinned_fast_parser_source_prediction': expected,
                            'Semantics_constructor_accepted': True})

print(json.dumps({'schema': 'native_helper_setup_trace_independent_v2_counterexamples',
                  'pinned_python_sources': PINS, 'fixed_v1_checks': fixed,
                  'remaining_header_counterexamples': counterexamples,
                  'guarded_synthetic_only': True, 'fast_parser_executed': False,
                  'actual_artifacts_or_tool_outputs_read': False, 'actual_jobs_audits_locks': False,
                  'source_corpus_projection_run': False, 'v2_source_clearance': False,
                  'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False},
                 indent=2, sort_keys=True))
