#!/usr/bin/env python3
"""Independent synthetic reproduction of unretained old launch option aliases."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import json
import tempfile
from unittest.mock import patch

CLOUD = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CLOUD))
import rocq_failed_main_prefix_common_v2 as C
from failed_main_prefix_test_support_v2 import FailedMainFixture, fake_only, sha

OUT = CLOUD / 'evidence/failed-main-prefix-independent-alias-v2'
OUT.mkdir(exist_ok=False)
with tempfile.TemporaryDirectory(prefix='independent-prefix-alias-') as temporary, fake_only():
    fixture = FailedMainFixture(Path(temporary))
    alias, other = Path(temporary) / 'launch-plan-alias', Path(temporary) / 'same-byte-plan.json'
    other.write_bytes(fixture.plan_path.read_bytes())
    alias.symlink_to(fixture.plan_path)
    launch = C.ext.read(fixture.launch_path)
    launch['command_argv'][launch['command_argv'].index('--plan') + 1] = str(alias)
    fixture.put(fixture.launch_path, launch)
    fixture.rearchive()
    original = C.old.verify_origin
    state = {'calls': 0, 'injected': False}
    def callback(*args, **kwargs):
        result = original(*args, **kwargs)
        state['calls'] += 1
        if state['calls'] == 2:
            alias.unlink(); alias.symlink_to(other); state['injected'] = True
        return result
    try:
        with patch.object(C.old, 'verify_origin', side_effect=callback):
            info, audit = C.verify_failed_origin(fixture.spec)
        row = {'accepted': True, 'alias_was_bound': str(alias) in audit.bindings,
               'canonical_request_plan': str(fixture.plan_path),
               'terminal_launch_plan': str(alias.resolve()), 'completed_count': len(info['modules'])}
    except Exception as exc:
        row = {'accepted': False, 'exception': type(exc).__name__ + ': ' + str(exc)}
    row.update(state, common_sha256=sha(CLOUD / 'rocq_failed_main_prefix_common_v2.py'),
               real_jobs_executed=False, actual_proof_or_prefix_read=False,
               proof_acceptance=False, full_port_complete=False, usable_as_origin=False)
    (OUT / 'result.json').write_text(json.dumps(row, indent=2) + '\n')
    (OUT / 'launch.json').write_text(json.dumps(launch, indent=2) + '\n')
    (OUT / 'origin-spec.json').write_text(json.dumps(fixture.spec, indent=2) + '\n')
    print(json.dumps(row), flush=True)
