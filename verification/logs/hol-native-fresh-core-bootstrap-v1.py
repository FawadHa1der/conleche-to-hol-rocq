"""Review-gated fresh-source core bootstrap; no compilation or Dynlink.

Invoke only in an explicitly released sole proof slot, with escalated host
monitor access. This helper never sends a command to any retained Linux parent.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import signal
import subprocess
import time
import traceback

R = Path(__file__).resolve().parents[3]
L = R / 'port/verification/logs'
D = R / '.proof-native/hol-small-prefix-v1/bootstrap-v1'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
parser = argparse.ArgumentParser()
parser.add_argument('--proposal-sha256', required=True)
parser.add_argument('--run-reviewed', action='store_true')
a = parser.parse_args()
proposal_path = L / 'hol-native-fresh-core-bootstrap-proposal-v1.json'
assert sha(proposal_path) == a.proposal_sha256, 'changed reviewed proposal'
d = json.loads(proposal_path.read_text())
assert sha(__file__) == d['runner_sha256'], 'changed reviewed runner'
assert d['limits'] == dict(seconds=180, group_rss_kib=1048576,
                          host_free_percent=20, host_free_kib=2097152)
for p, h in d['pinned_files'].items():
    assert sha(p) == h, ('changed bootstrap input', p)
assert Path(d['stdin']).read_bytes() == b'quit\n'
assert d['command'] == [d['native_ocamlrun'], d['fresh_source_kernel']]
assert d['load_objects'] == [] and d['compile_commands'] == []

def host_sample():
    vm = subprocess.check_output(['/usr/bin/vm_stat'], text=True, timeout=10)
    page = int(re.search(r'page size of (\d+) bytes', vm).group(1))
    pages = int(re.search(r'^Pages free:\s+(\d+)\.', vm, re.M).group(1))
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'],
                                       text=True, timeout=10)
    percent = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
    return dict(actual_free_kib=pages*page//1024, pressure_free_percent=percent,
                page_size=page, free_pages=pages)

def group_rows(pgid):
    raw = subprocess.check_output(['/bin/ps', '-axo', 'pid=,ppid=,pgid=,rss=,comm='],
                                  text=True, timeout=10)
    rows = []
    for line in raw.splitlines():
        fields = line.split(None, 4)
        if len(fields) == 5 and int(fields[2]) == pgid:
            rows.append(dict(pid=int(fields[0]), ppid=int(fields[1]),
                             pgid=int(fields[2]), rss_kib=int(fields[3]),
                             command=fields[4]))
    return rows

initial = host_sample()
assert d['prelaunch_headroom_kib'] == (d['limits']['host_free_kib'] + d['limits']['group_rss_kib'])
assert initial['actual_free_kib'] >= d['prelaunch_headroom_kib'], initial
assert initial['pressure_free_percent'] >= d['limits']['host_free_percent'], initial
# Verify monitor visibility before any proof launch. Failure here is fail-closed.
assert group_rows(os.getpgrp()), 'host process monitor is unavailable'
if not a.run_reviewed:
    print(json.dumps(dict(status='inputs_and_host_monitors_verified_no_proof_launched',
                          proposal_sha256=a.proposal_sha256, host=initial)))
    raise SystemExit(0)

stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
run = D / 'runs' / stamp
run.mkdir(parents=True, exist_ok=False)
log = run / 'bootstrap.log'
report_path = run / 'checkpoint.json'
env = dict(os.environ)
for name in ['CAML_LD_LIBRARY_PATH', 'OCAMLLIB', 'CAMLLIB', 'OCAMLPATH',
             'HOLLIGHT_LOAD_PATH', 'HOLLIGHT_DIR', 'OCAMLRUNPARAM',
             'LD_LIBRARY_PATH', 'DYLD_LIBRARY_PATH', 'DYLD_INSERT_LIBRARIES',
             'OCAMLPARAM','OCAML_TOPLEVEL_PATH','CAML_DEBUG_FILE',
             'DYLD_FALLBACK_LIBRARY_PATH','DYLD_FRAMEWORK_PATH','DYLD_FALLBACK_FRAMEWORK_PATH']:
    env.pop(name, None)
env.update(d['environment'])
proc = None
start = time.monotonic()
peak = 0
min_free = initial['actual_free_kib']
min_percent = initial['pressure_free_percent']
stop = None
error = None
samples = []
cleanup = []
report = dict(status='not_passed', proposal_sha256=a.proposal_sha256,
              platform=platform.platform(), machine=platform.machine(),
              environment=d['environment'], command=d['command'],
              limits=d['limits'], initial_host_sample=initial,
              stdin_sha256=sha(d['stdin']), original_linux_processes_untouched=True,
              scope=d['scope'])

def interrupted(signum, frame):
    raise RuntimeError('native bootstrap interrupted by signal ' + str(signum))

def deadline_expired(signum, frame):
    raise TimeoutError('native bootstrap unchanged 180 second deadline')

signal.signal(signal.SIGTERM, interrupted)
signal.signal(signal.SIGALRM, deadline_expired)
signal.setitimer(signal.ITIMER_REAL, d['limits']['seconds'])
try:
    with log.open('x') as output, Path(d['stdin']).open('rb') as inp:
        proc = subprocess.Popen(d['command'], cwd=d['cwd'], env=env, stdin=inp,
                                stdout=output, stderr=subprocess.STDOUT,
                                start_new_session=True)
        report['pid'] = proc.pid
        report['pgid'] = proc.pid
        report['start_identity'] = subprocess.check_output(
            ['/bin/ps', '-p', str(proc.pid), '-o', 'pid=,pgid=,lstart=,comm='],
            text=True, timeout=10).strip()
        while proc.poll() is None:
            rows = group_rows(proc.pid)
            if not rows:
                if proc.poll() is not None:
                    break  # Normal child-exit race; postchecks still require exit0.
                raise RuntimeError('active native child has no visible group RSS sample')
            host = host_sample()
            elapsed = time.monotonic()-start
            rss = sum(row['rss_kib'] for row in rows)
            peak = max(peak, rss)
            min_free = min(min_free, host['actual_free_kib'])
            min_percent = min(min_percent, host['pressure_free_percent'])
            sample = dict(elapsed_seconds=round(elapsed, 3), group_rss_kib=rss,
                          host=host, processes=rows)
            samples.append(sample)
            if (elapsed > d['limits']['seconds'] or
                rss > d['limits']['group_rss_kib'] or
                host['actual_free_kib'] < d['limits']['host_free_kib'] or
                host['pressure_free_percent'] < d['limits']['host_free_percent']):
                stop = sample
                break
            time.sleep(.25)
except BaseException:
    error = traceback.format_exc()
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)
    # Reap this exact newly created child even if a monitor/hash/output fails.
    # The group is exclusively created above, never a retained parent group.
    if proc is not None:
        try:
            rows = group_rows(proc.pid)
            if rows or proc.poll() is None:
                cleanup.append(dict(signal='SIGTERM', rows=rows))
                try: os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError: pass
                until = time.monotonic()+5
                while time.monotonic()<until:
                    proc.poll()
                    if not group_rows(proc.pid): break
                    time.sleep(.1)
                rows = group_rows(proc.pid)
                if rows or proc.poll() is None:
                    cleanup.append(dict(signal='SIGKILL', rows=rows))
                    try: os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError: pass
            proc.wait(timeout=5)
            until = time.monotonic()+5
            while group_rows(proc.pid) and time.monotonic()<until: time.sleep(.1)
        except BaseException:
            error = (error or '')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
            try: os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            try: proc.wait(timeout=5)
            except BaseException: error += '\nREAP FAILURE\n'+traceback.format_exc()
        report['exit_code'] = proc.returncode
    report.update(elapsed_seconds=round(time.monotonic()-start, 3),
                  peak_group_rss_kib=peak, minimum_actual_free_kib=min_free,
                  minimum_pressure_free_percent=min_percent,
                  guard_stop=stop, exception=error, samples=samples, cleanup=cleanup)
    print('ACTUAL NATIVE CORE CHILD EXIT '+str(proc.returncode if proc else None), flush=True)

try:
    report['remaining_group_processes'] = group_rows(proc.pid) if proc else []
    for p, h in d['pinned_files'].items():
        assert sha(p) == h, ('bootstrap input changed during run', p)
    text = log.read_text() if log.exists() else ''
    markers = text.count('[FIELD DEBUG READY]')
    audit_matches = re.findall(r"\[NATIVE HOL CORE AUDIT PASS\] exactly_three_source_axioms=true closed_definitions=(\d+) closed_rewrites=(\d+) closed_reflexivity_rewrite=true", text)
    audited = (len(audit_matches)==1 and int(audit_matches[0][0])>0 and int(audit_matches[0][1])>0)
    ordered = audited and markers==1 and text.index('[NATIVE HOL CORE AUDIT PASS]') < text.index('[FIELD DEBUG READY]')
    failures = [word for word in d['forbidden_log_markers'] if word in text]
    report.update(ready_marker_count=markers, core_audit_matches=audit_matches,core_audit_before_ready=ordered,forbidden_log_markers_found=failures,
                  log=str(log), log_sha256=sha(log) if log.exists() else None)
    passed = (proc is not None and proc.returncode == 0 and stop is None and
              error is None and not cleanup and markers == 1 and ordered and not failures and
              not report['remaining_group_processes'])
    report['status'] = ('native_fresh_source_core_bootstrap_passed' if passed else
                        'native_fresh_source_core_bootstrap_failed_or_guarded')
except BaseException:
    report['postcheck_exception'] = traceback.format_exc()
    passed = False
report_path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(dict(status=report['status'], checkpoint=str(report_path),
    sha256=sha(report_path), elapsed_seconds=report['elapsed_seconds'],
    peak_group_rss_kib=peak, minimum_actual_free_kib=min_free,
    minimum_pressure_free_percent=min_percent)))
raise SystemExit(0 if passed else 1)
