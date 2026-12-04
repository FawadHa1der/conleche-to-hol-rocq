"""Replay preserved independent V1/V2 cases against the exact V3 candidate.

Retained fixture functions and six earlier repair checks are reused verbatim
from pinned independent sources. No runtime, artifact or provenance authority.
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
    'native_helper_semantics_core_v2': '072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b',
    'native_helper_setup_trace_semantics_v3': '323b319f03907060fdc0c64ab4026d25c8ec7bd0265d30b8cacc58c2bb7160d4',
}


def read_pin(path, digest):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    return raw


def load(name):
    path = BASE / (name + '.py')
    raw = read_pin(path, PINS[name])
    module = types.ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(raw, str(path), 'exec'), module.__dict__)
    return module


C, R, H, S = [load(name) for name in PINS]
v1_path = BASE / 'evidence/native-helper-setup-trace-independent-rejection-v1/counterexamples.py'
v1 = read_pin(v1_path, 'f309fe47f30cc347774beff86eb185aaa9ecc62530fa894252b76f46e9f682ef')
names = {'package', 'fixture', 'forbidden', 'captions'}
nodes = [node for node in ast.parse(v1).body if isinstance(node, ast.FunctionDef) and node.name in names]
assert {node.name for node in nodes} == names
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(v1_path), 'exec'), globals())

v2_path = BASE / 'evidence/native-helper-setup-trace-independent-rejection-v2/counterexamples.py'
v2 = read_pin(v2_path, 'e7054e630089393aca80ae68e3c3931e58247cacd87ff3d6031503e988beff4d')
v2_result_path = BASE / 'evidence/native-helper-setup-trace-independent-rejection-v2/counterexamples.json'
v2_result = json.loads(read_pin(v2_result_path, 'ead696a4a322f947e8c94d33a931d658f159823caeceb7ed31ca7ffbad833880'))
ROOT = ('p', ('A', 'Root'))
fixed, counterexamples = [], []
block = next(node for node in ast.parse(v2).body if isinstance(node, ast.With))
boundary = next(i for i, node in enumerate(block.body)
                if isinstance(node, ast.For) and isinstance(node.target, ast.Name) and node.target.id == 'control')
assert boundary > 0
# The prefix includes all real-operation guards and exactly six earlier fixes;
# the obsolete V2 assertions after this boundary are not executed.
prefix = ast.With(items=block.items, body=block.body[:boundary], type_comment=None)
ast.copy_location(prefix, block)
exec(compile(ast.fix_missing_locations(ast.Module(body=[prefix], type_ignores=[])), str(v2_path), 'exec'), globals())
assert len(fixed) == 6

rejections, positives = [], []
with ExitStack() as guards:
    for target in ('subprocess.Popen', 'subprocess.run', 'subprocess.call',
                   'subprocess.check_call', 'subprocess.check_output', 'os.system',
                   'os.fork', 'os.forkpty', 'os.posix_spawn', 'os.posix_spawnp',
                   'os.kill', 'os.waitpid', 'fcntl.flock', 'fcntl.lockf',
                   'builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat',
                   'os.scandir', 'os.listdir', 'os.walk', 'os.readlink'):
        guards.enter_context(patch(target, side_effect=forbidden))
    guards.enter_context(patch.object(C, 'artifact_registry', side_effect=forbidden))
    for case in v2_result['remaining_header_counterexamples']:
        raw = bytes.fromhex(case['source_bytes_hex'])
        try:
            H.parse_header(raw)
        except H.SemanticError:
            pass
        else:
            raise AssertionError('preserved malformed header accepted: ' + case['case'])
        try:
            fixture({'A/Root.lean': raw.decode(), 'A/Middle.lean': 'module\nprelude\n',
                     'A/Leaf.lean': 'module\nprelude\n'})
        except H.SemanticError:
            pass
        else:
            raise AssertionError('Semantics accepted malformed header: ' + case['case'])
        rejections.append({'case': case['case'], 'parser_rejected': True, 'constructor_rejected': True})
    for control in ['\v', '\f']:
        for kind, text in [('block', '/- x' + control + 'y -/\nmodule\nprelude\n'),
                           ('line', '-- x' + control + 'y\nmodule\nprelude\n')]:
            header = H.parse_header(text.encode())
            assert header.is_module and header.prelude and not header.imports
            positives.append(kind + '_comment_control_' + control.encode().hex())
    header = H.parse_header(b'/- outer /- nested -/ end -/\nmodule\nprelude\n')
    assert header.is_module and header.prelude and not header.imports
    positives.append('ordinary_nested_comment')

print(json.dumps({'schema': 'native_helper_setup_trace_independent_targeted_checks_v3',
                  'pinned_python_sources': PINS, 'fixed_v1_checks': fixed,
                  'preserved_v2_counterexamples_rejected': rejections,
                  'positive_comment_cases': positives, 'guarded_synthetic_only': True,
                  'actual_capabilities': None, 'actual_artifacts_or_tool_outputs_read': False,
                  'actual_jobs_audits_locks': False, 'source_corpus_projection_run': False,
                  'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False},
                 indent=2, sort_keys=True))
