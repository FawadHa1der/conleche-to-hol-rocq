#!/usr/bin/env python3
"""Independent source/fixture review; forbid proof processes, locks and native evidence reads."""
import contextlib
import datetime
import fcntl
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(CLOUD))
sys.dont_write_bytecode = True


def prohibit(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes)):
        name = str(args[0])
        if '/.proof-native/' in name:
            raise AssertionError('actual native build/evidence reads forbidden during source review')
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.forkpty', 'os.posix_spawn'):
        raise AssertionError('process creation forbidden during source review')


sys.addaudithook(prohibit)
import review_hol_checked_parts4 as review
import test_review_hol_checked_parts4 as test_module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


pins = {
    'verification/cloud/review_hol_checked_parts4.py': '1324fe0a439fe7f7ac47b3869ddd65bc65de74ec8f34108d028535ba23d2b4a5',
    'verification/cloud/test_review_hol_checked_parts4.py': 'a41b8738104f1d5c289fe0ae9830d66a716e6b832ba59c3ba20e84214510c672',
    'verification/cloud/rebuild_hol_checked_parts4_v2.py': 'a4a862274e549beca3668b574b68f229b0678e306f64e00c49b3cafb7fbffcd0',
    'verification/cloud/review_hol_checked_parts56.py': '3f28eaab71b2da9de0885cbedf8ef7ed6145dc6efc83b576875d2a83255377d7',
    'verification/cloud/linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
for name, expected in pins.items():
    assert sha(ROOT / name) == expected
manifest_path = CLOUD / 'evidence/checked-parts4-validator-source-v1/manifest.json'
manifest = json.loads(manifest_path.read_text())
for name, expected in manifest['pins'].items():
    assert sha(ROOT / name) == expected
assert manifest['actual_checked_parts4_evidence_accessed'] is False
assert manifest['proof_or_compiler_executed'] is False

with contextlib.ExitStack() as stack:
    for obj, attr in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock'), (review.linux_job, 'run')):
        stack.enter_context(patch.object(obj, attr, side_effect=AssertionError('process/runner/lock forbidden')))
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromModule(test_module))
    assert result.wasSuccessful() and result.testsRun == 7
    with (HERE / 'tests.log').open('x') as out:
        out.write(stream.getvalue())

    # Real frozen source contracts and real recipe, with wholly fictitious build paths.
    prior_contract, units, sources, expected, provenance, scopes = review.four.source_contract(CLOUD)
    assert len(units) == 4 and len(expected) == 9 and len(sources) == 7
    fixture = Path('/fixture-checked-parts4-independent-source-review')
    paths = [fixture / name for name in ('prefix', 'core', 'foundation', 'checker', 'base32', 'base64',
                                        'relational11', 'table21', 'prior56', 'build4')]
    core_result = {'stdlib': str(fixture / 'stdlib'),
                   'package_dirs': {name: str(fixture / name) for name in ('camlp5', 'zarith')}}
    commands = review.four.checked_parts4_recipe(*paths, core_result, prior_contract, units, scopes)
    assert len(commands) == 10
    assert [row['label'] for row in commands] == [
        'compile_Checked_parts4_prestate', *['compile_' + unit for unit in units],
        'compile_Native_checked_parts4_export_audit', 'compile_Checked_parts4_ledger',
        'link', 'objinfo', 'checked_parts4_replay']
    assert [row['seconds'] for row in commands] == [90] * 8 + [30, 720]
    for row, unit in zip(commands[1:5], units):
        argv = row['command']
        assert [argv[n + 1] for n, token in enumerate(argv) if token == '-open'] == scopes[unit]
        assert argv[-4:] == ['-c', unit.lower() + '.ml', '-o', unit.lower() + '.cmo']
    catalog, rel_units, table_units, table_scopes, previous_units, _, _, _, previous_scopes = prior_contract
    prior_recipe = review.four.checked.checked_parts56_recipe(
        *paths[:9], core_result, catalog, rel_units, table_units, table_scopes, previous_units, previous_scopes)
    old_link = next(row['command'] for row in prior_recipe if row['label'] == 'link')
    old_objects = old_link[old_link.index('zarith.cma') + 1:-2]
    link = commands[7]['command']
    objects = link[link.index('zarith.cma') + 1:-2]
    suffix = ['checked_parts4_prestate.cmo', *[unit.lower() + '.cmo' for unit in units],
              'native_checked_parts4_export_audit.cmo', 'checked_parts4_ledger.cmo']
    assert objects == old_objects + [str(paths[-1] / name) for name in suffix]
    math_units = catalog['load_order'][:118] + rel_units + table_units + previous_units + units
    assert len(math_units) == len(set(math_units)) == 210
    for unit in math_units:
        assert sum(Path(path).name == unit.lower() + '.cmo' for path in objects) == 1

for name, expected_pin in pins.items():
    assert sha(ROOT / name) == expected_pin
report = {
    'schema': 'checked_parts4_actual_validator_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'source_review_cleared_for_readonly_actual_audit_after_coordinator_terminal_confirmation',
    'blocking_findings': [],
    'reviewer': '/root/worker_wait',
    'pins': pins,
    'author_source_manifest_sha256': sha(manifest_path),
    'review_script_sha256': sha(Path(__file__)),
    'tests_log_sha256': sha(HERE / 'tests.log'),
    'tests_passed': result.testsRun,
    'pure_recipe': {'commands': 10, 'compiler_commands': 7, 'math_sources': units,
                    'exports': [row['name'] for row in expected], 'prefix_math_units': 210,
                    'prior_math_units': 206, 'full_prior_object_link_prefix_equal': True,
                    'ordered_historical_opens_equal': True, 'command_seconds': [row['seconds'] for row in commands]},
    'reviewed': [
        'Pinned a4a8 driver and 3f28 predecessor auditor are checked before any result is accepted.',
        'Driver verifies fixed actual56 result, ledger, actual-review and timing-receipt anchors and recursively reruns the complete predecessor receipt/source/state audit.',
        'Every exact staged source is rehashed; initial inherited-plus-new input inventory must equal reconstructed base and final boundaries must agree.',
        'All ten commands must match exact argv, order, cwd and output sets; common verifier binds receipt/request hashes, executable, runner, source/library/object bytes, evidence files, status, exit and failure fields.',
        'Each command input map must equal the growing base-plus-produced-output inventory; the full chain and final inventory are independently checked.',
        'Receipt policies require 1 GiB RSS, 7 GiB reserve, 0.1-second sampling and exact 90/30/720-second recipe limits, including sampled RSS/headroom bounds.',
        'Replay and objinfo attempt fields must identify the last two reconstructed commands.',
        'Actual raw replay is parsed for exact nine named ordered export encodings and zero export hypotheses/free variables, with unique final pass markers.',
        'Same-process complete checked56 predecessor ledger is compared exactly; ordered axioms/rewrites/definition tail and previous type/constant registry are preserved, with measured new definitions.',
        'Parsed ledger must equal the stored ledger whose bytes match the result hash.',
        'Required false fields forbid full-port, port-proof and registry446 claims; recovered ordered opens are distinguished from unrecovered full historical compiler argv.',
        'Main writes only a fresh exclusive report after verification; no compiler, process, runner or proof-lock path is called by the auditor.'
    ],
    'limits': ['Source review and isolated boundary tests only; no actual checked4 result, build, receipt or log was read.',
               'Seven supplied tests cover boundary and policy rejection, not a synthetic end-to-end predecessor chain.',
               'Evidence integrity relies on trusted frozen source/review anchors and workspace bytes, not authentication against wholesale adversarial replacement.'],
    'actual_checked_parts4_evidence_accessed': False,
    'proof_or_compiler_executed': False,
    'process_runner_and_lock_blocked': True,
    'proof_acceptance': False,
    'full_port_complete': False,
}
path = CLOUD / 'hol-checked-parts4-validator-independent-source-review-v1.json'
with path.open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
for file in HERE.iterdir():
    if file.is_file():
        file.chmod(0o444)
print(json.dumps({'review': str(path.relative_to(ROOT)), 'sha256': sha(path),
                  'tests_passed': result.testsRun, 'proof_or_compiler_executed': False}, indent=2))
