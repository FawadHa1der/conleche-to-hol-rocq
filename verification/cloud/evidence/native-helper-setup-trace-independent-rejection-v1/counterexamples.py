"""Guarded counterexamples against the immutable setup/trace V1 candidate.

No native/Lean process, actual artifact, runtime fact, audit, registry or lock.
Expected visibility and caption literals are independently read from pinned
Lake sources, not calculated by the candidate under review.
"""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from contextlib import ExitStack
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
    'native_helper_setup_trace_semantics_v1': '63441cf1c2b154669b2b026a15735d3c8061c6a33dac3eb329f318ec1a25448d',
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


def package(config, sources, root='STAGED/p'):
    cfg = config.encode()
    files = {k: v.encode() for k, v in sources.items()}
    return {'root': root, 'config': cfg, 'sources': files,
            'inventory': {'lakefile.toml': hashlib.sha256(cfg).hexdigest(),
                          **{k: hashlib.sha256(v).hexdigest() for k, v in files.items()}}}


def fixture(sources, executable=False):
    config = 'name="Pkg"\n[[lean_lib]]\nname="A"\n'
    if executable:
        config += '[[lean_exe]]\nname="run"\nroot="A.Root"\n'
    inputs = {'p': package(config, sources)}
    targets = [('p', 'executable', 'run')] if executable else [('p', 'module', 'A.Root')]
    roots = {'p': '/hypothetical/p'}
    model = S.Semantics('4.35.0', inputs, targets, roots)
    artifacts = {}
    for key, mod in model.modules.items():
        extensions = ['olean', 'ilean', 'c', 'c.o.export']
        if mod.header.is_module:
            extensions += ['olean.server', 'olean.private', 'ir.sig', 'ir']
        for ext in extensions:
            artifacts[model.artifact_path(key, ext)] = b'a'
    if executable:
        artifacts['/hypothetical/p/.lake/build/bin/run'] = b'a'
    facts = S.ToolFacts(S.COMMITS['4.35.0'], '4.35.0', 'x86_64-unknown-linux-gnu')
    return S.Semantics('4.35.0', inputs, targets, roots, artifacts, facts, {'p': False})


def forbidden(*args, **kwargs):
    raise AssertionError('real operation prohibited in synthetic counterexample')


def captions(trace):
    return [trace.caption] + [c for child in trace.inputs for c in captions(child)]


ROOT = ('p', ('A', 'Root'))
rows = []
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
        assert actual != expected
        rows.append({'case': label, 'candidate_transitive_olean_part_count': actual,
                     'source_required_count': expected, 'mismatch_reproduced': True})

    sources = {'A/Root.lean': 'module\nprelude\nimport A.Leaf\n',
               'A/Leaf.lean': 'module\nprelude\n'}
    model = fixture(sources)
    trace = model.derive_trace('module', ROOT)
    metadata = {'schemaVersion': '2025-09-10', 'depHash': f'{trace.hash:016x}',
                'inputs': trace.serialized_inputs(), 'outputs': model.derive_outputs('module', ROOT),
                'log': [], 'synthetic': False}
    # This baseline is deliberately candidate-derived, not a genuine Lake trace.
    assert model.check_trace('module', ROOT, json.dumps(metadata).encode())['dependency_trace_semantics_match']
    expected_captions = {'isModule': 'isModule: true', 'Module.name': 'Module.name: A.Root',
                         'Package.id?': 'Package.id?: (some Pkg)', 'Module.leanArgs': 'Module.leanArgs: #[]'}
    actual_captions = [row[0] for row in metadata['inputs'][-4:]]
    assert actual_captions == list(expected_captions)
    corrected = copy.deepcopy(metadata)
    for row in corrected['inputs']:
        if row[0] in expected_captions:
            row[0] = expected_captions[row[0]]
    try:
        model.check_trace('module', ROOT, json.dumps(corrected).encode())
    except H.SemanticError as error:
        rejection = str(error)
    else:
        raise AssertionError('V1 unexpectedly accepted corrected source captions')
    assert rejection == 'ordered trace input tree mismatch'
    rows.append({'case': 'module_addPureTrace_captions', 'candidate_derived_baseline_accepted': True,
                 'baseline_is_actual_lake_evidence': False, 'candidate_captions': actual_captions,
                 'source_required_captions': list(expected_captions.values()),
                 'corrected_captions_rejected_with_same_depHash': rejection})

    object_captions = captions(model.derive_trace('object', ROOT))
    exe_model = fixture(sources, executable=True)
    exe_captions = captions(exe_model.derive_trace('executable', ('p', 'run')))
    expected_native = {
        'traceArgs': 'traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]',
        'Module.moreLinkArgs': 'Module.moreLinkArgs: #[]',
        'LeanExe.exeOnlyLinkArgs': 'LeanExe.exeOnlyLinkArgs: #[]',
    }
    assert 'traceArgs' in object_captions
    assert all(name in exe_captions for name in ['Module.moreLinkArgs', 'LeanExe.exeOnlyLinkArgs'])
    assert not any(value in object_captions + exe_captions for value in expected_native.values())
    rows.append({'case': 'native_addPureTrace_captions', 'candidate_captions': list(expected_native),
                 'source_required_captions': list(expected_native.values()), 'mismatch_reproduced': True})

    inputs = {'p': package('name="P"\n[[lean_lib]]\nname="A"\n',
                           {'A.lean': 'module\nprelude\nimport B\n'}),
              'q': package('name="Q"\n[[lean_lib]]\nname="B"\n',
                           {'B.lean': 'module\nprelude\n'}, 'STAGED/p/.lake/packages/Q')}
    model = S.Semantics('4.35.0', inputs, [('p', 'module', 'A')],
                        {'p': '/hypothetical/p', 'q': '/hypothetical/p/.lake/packages/Q'},
                        capabilities={'p': True, 'q': False})
    assert dict(model._capabilities) == {'p': True, 'q': False}
    rows.append({'case': 'mixed_workspace_capability', 'inconsistent_map_accepted': dict(model._capabilities),
                 'source_requirement': 'one zero-argument runtime hasLLVMBackend() for the selected workspace'})

print(json.dumps({'schema': 'native_helper_setup_trace_independent_v1_counterexamples',
                  'pinned_python_sources': PINS, 'counterexamples': rows,
                  'guarded_synthetic_only': True, 'actual_capabilities': None,
                  'actual_artifacts_or_tool_outputs_read': False, 'actual_jobs_audits_locks': False,
                  'source_corpus_projection_run': False, 'v1_source_clearance': False,
                  'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False},
                 indent=2, sort_keys=True))
