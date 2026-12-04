"""Fake-only original-launch alias counterexample for frozen c511 candidate.

Prints a diagnostic; no actual proof inputs, subprocesses or locks permitted.
Run under isolated Python with verification/cloud explicitly on sys.path.
"""
import sys
sys.dont_write_bytecode = True
import json
from pathlib import Path
import tempfile
from unittest.mock import patch
from failed_main_prefix_test_support import FailedMainFixture, fake_only, sha
import rocq_failed_main_prefix_common as common

assert common.SELF_SHA == 'c511f163d98d4df7a74b776bb74f8270f173cd93af5d29b588c60fdaf755983b'
with tempfile.TemporaryDirectory(prefix='fake-prefix-launch-alias-') as temp, fake_only():
    base = Path(temp)
    fixture = FailedMainFixture(base)
    alias = base / 'launch-plan-alias.json'
    alias.symlink_to(fixture.plan_path)
    alternative = base / 'different-path-same-plan.json'
    alternative.write_bytes(fixture.plan_path.read_bytes())
    launch = json.loads(fixture.launch_path.read_text())
    launch['command_argv'][launch['command_argv'].index('--plan') + 1] = str(alias)
    fixture.put(fixture.launch_path, launch)
    fixture.rearchive()
    original = common.old.verify_origin
    state = {'calls': 0, 'retargeted': False}
    def wrapped(*args, **kwargs):
        value = original(*args, **kwargs)
        state['calls'] += 1
        if state['calls'] == 2:
            alias.unlink()
            alias.symlink_to(alternative)
            state['retargeted'] = True
        return value
    with patch.object(common.old, 'verify_origin', side_effect=wrapped):
        info, audit = common.verify_failed_origin(fixture.spec)
    print(json.dumps({'accepted': True, 'common_sha256': common.SELF_SHA,
        'alias_was_bound': str(alias) in audit.bindings,
        'retargeted_path_is_original_request_plan': alias.resolve() == fixture.plan_path,
        'completed_modules': len(info['modules']), **state,
        'real_proof_tools_executed': False, 'actual_prefix_or_build_read': False,
        'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
