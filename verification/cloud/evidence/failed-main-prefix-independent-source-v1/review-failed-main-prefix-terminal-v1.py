#!/usr/bin/env python3
"""Independent pure final-observation and private-directory attacks."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import json
import os
import tempfile
from unittest.mock import patch

CLOUD = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CLOUD))
from failed_main_prefix_test_support import fake_only, sha
from test_rocq_failed_main_prefix import Case, C, reviewer

OUT = CLOUD / 'evidence/failed-main-prefix-independent-terminal-v1'
OUT.mkdir(exist_ok=False)
results = []
def save(label, passed, detail=None):
    row = {'label': label, 'accepted': passed, 'detail': detail}
    results.append(row)
    (OUT / 'results-in-progress.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(row), flush=True)

with tempfile.TemporaryDirectory(prefix='independent-prefix-terminal-') as temporary, fake_only():
    case = Case(Path(temporary))
    private_home = case.build / 'runtime-home'
    external_home = Path(temporary) / 'external-empty-home'
    external_home.mkdir()
    private_home.rmdir(); private_home.symlink_to(external_home, target_is_directory=True)
    result = case.run()
    save('producer_accepts_external_runtime_home_alias', result['status'] == 'new_closed_prefix_recursive_kernel_passed', result.get('exception'))
    if result['status'] == 'new_closed_prefix_recursive_kernel_passed':
        try:
            report = case.audit()
            save('completed_auditor_accepts_external_runtime_home_alias', True, report['status'])
        except Exception as exc:
            save('completed_auditor_accepts_external_runtime_home_alias', False, str(exc))
    private_home.unlink(); private_home.mkdir()
    result_path = case.build / 'failed-main-prefix-result.json'
    receipt = Path(C.ext.read(result_path)['commands'][-1]['receipt'])
    log = receipt.with_name('command.log')
    base_log = log.read_bytes()
    code = reviewer.code_guard

    def attack(label, action, restore):
        state = {'count': 0}
        def callback():
            code(); state['count'] += 1
            if state['count'] == 2:
                action()
        try:
            with patch.object(reviewer, 'code_guard', side_effect=callback):
                report = reviewer.verify_completed(result_path, sha(result_path), case.request_sha, case.preflight_sha)
            save(label, True, {'status': report['status'], 'callback_count': state['count']})
        except Exception as exc:
            save(label, False, {'exception': type(exc).__name__ + ': ' + str(exc), 'callback_count': state['count']})
        finally:
            restore()

    def write_log():
        log.chmod(0o644); log.write_bytes(base_log + b'late bytes\n')
    attack('late_kernel_content_after_final_source_guard', write_log, lambda: log.write_bytes(base_log))
    extra = case.fixture.prefix / 'lib/late-unlisted.cmi'
    attack('late_prefix_membership_after_final_source_guard', lambda: extra.write_text('not an actual library'), lambda: extra.unlink(missing_ok=True))
    runtime = case.fixture.prefix / 'bin/coqchk'
    runtime_bytes, runtime_mode = runtime.read_bytes(), runtime.stat().st_mode
    alternate = Path(temporary) / 'same-byte-tool'; alternate.write_bytes(runtime_bytes); alternate.chmod(runtime_mode)
    def alias():
        runtime.unlink(); runtime.symlink_to(alternate)
    def undo_alias():
        runtime.unlink(); runtime.write_bytes(runtime_bytes); runtime.chmod(runtime_mode)
    attack('late_tool_same_byte_alias_after_final_source_guard', alias, undo_alias)

(OUT / 'results.json').write_text(json.dumps({'cases': results,
    'actual_proof_or_prefix_read': False, 'real_jobs_executed': False,
    'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}, indent=2) + '\n')
