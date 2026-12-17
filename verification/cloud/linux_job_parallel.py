#!/usr/bin/env python3
"""Run one Linux proof-tool command with durable, non-accepting evidence.

A successful command is NOT proof acceptance. This runner never changes accepted
counts or checkpoints. Use a separately reviewed compiler/kernel protocol.
All cooperating compiler/HOL/kernel jobs must use the same --lock path.
"""
import argparse
import ctypes
import datetime as dt
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
import uuid

GIB = 1024 ** 3
DEFAULT_LOCK = Path('/workspace/.proof-linux/proof.lock')


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def _input_sha256(paths):
    """Read every byte on every sweep. File sizes only determine scheduling."""
    from concurrent.futures import ThreadPoolExecutor

    paths = list(paths)
    large = [(size, i) for i, path in enumerate(paths)
             if (size := path.stat().st_size) >= 1024 ** 2]
    if not large:
        return {str(p): sha(p) for p in paths}
    # Start the longest reads first. Keep small files in the caller and join
    # all workers on success or failure before returning to the supervisor.
    with ThreadPoolExecutor(max_workers=3, thread_name_prefix='linux-job-sha256') as pool:
        tasks = {i: pool.submit(sha, paths[i]) for _, i in sorted(large, reverse=True)}
        small = {i: sha(p) for i, p in enumerate(paths) if i not in tasks}
        return {str(p): tasks[i].result() if i in tasks else small[i]
                for i, p in enumerate(paths)}


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def exclusive_json(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())


def memory_sample(proc=Path('/proc'), cgroup=Path('/sys/fs/cgroup')):
    """Conservative headroom: min(host available, each visible cgroup remainder).

    Cgroup usage includes charged file cache; no speculative reclaim is added.
    Inspect memory.high as well as memory.max at all visible ancestors. The
    mount can hide host ancestors; record this namespace limitation explicitly.
    """
    fields = dict(line.split(':', 1) for line in (proc / 'meminfo').read_text().splitlines())
    available = int(fields['MemAvailable'].split()[0]) * 1024
    total = int(fields['MemTotal'].split()[0]) * 1024
    entries = [line.split(':', 2) for line in (proc / 'self/cgroup').read_text().splitlines()]
    relative = next((x[2] for x in entries if x[:2] == ['0', '']), None)
    if relative is None:
        raise RuntimeError('cgroup v2 unified memory accounting required')
    # A namespaced /proc path may name an inaccessible host ancestor. Never
    # silently substitute the root in that case.
    if '..' in Path(relative).parts:
        raise RuntimeError('cgroup path escapes visible hierarchy')
    root = cgroup.resolve()
    current = (root / relative.lstrip('/')).resolve()
    if current != root and root not in current.parents:
        raise RuntimeError('cgroup outside mounted hierarchy')
    ancestors = []
    headroom = available
    for directory in [current, *current.parents]:
        if directory != root and root not in directory.parents:
            break
        usage = int((directory / 'memory.current').read_text().strip())
        limits = {}
        for name in ('memory.max', 'memory.high'):
            text = (directory / name).read_text().strip()
            limit = None if text == 'max' else int(text)
            limits[name] = limit
            if limit is not None:
                headroom = min(headroom, max(0, limit - usage))
        events = dict(line.split() for line in (directory / 'memory.events').read_text().splitlines())
        ancestors.append({'path': str(directory), 'usage_bytes': usage,
                          'limits_bytes': limits, 'events': {k: int(v) for k, v in events.items()}})
        if directory == root:
            break
    return {'utc': utc(), 'host_total_bytes': total, 'host_available_bytes': available,
            'cgroups': ancestors, 'effective_headroom_bytes': headroom,
            'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable'}


def process_info(pid, proc=Path('/proc')):
    try:
        raw = (proc / str(pid) / 'stat').read_text()
    except (FileNotFoundError, ProcessLookupError):
        return None
    # comm may contain spaces and parentheses; fields after final ')' start at 3.
    fields = raw[raw.rfind(')') + 2:].split()
    return {'pid': pid, 'state': fields[0], 'ppid': int(fields[1]), 'pgrp': int(fields[2]), 'start_ticks': int(fields[19]),
            'rss_bytes': int(fields[21]) * os.sysconf('SC_PAGE_SIZE')}


def group_members(group):
    members = []
    for entry in Path('/proc').iterdir():
        if entry.name.isdigit():
            info = process_info(int(entry.name))
            if info is not None and info['pgrp'] == group:
                members.append(info)
    return members


def enable_subreaper():
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # Linux PR_SET_CHILD_SUBREAPER
        raise OSError(ctypes.get_errno(), 'cannot enable child subreaper')


def all_processes():
    result = {}
    for entry in Path('/proc').iterdir():
        if entry.name.isdigit():
            info = process_info(int(entry.name))
            if info is not None:
                result[info['pid']] = info
    return result


def owned_members(leader, existing_children, known):
    table = all_processes()
    owned = {leader['pid']}
    # The caller must not launch concurrent unrelated subprocesses while run()
    # is active. Existing children are excluded; orphaned job children become
    # direct children of this subreaper even when they escaped the job session.
    for pid, info in table.items():
        if info['ppid'] == os.getpid() and pid not in existing_children:
            owned.add(pid)
        if known.get(pid) == info['start_ticks']:
            owned.add(pid)
    while True:
        extra = {pid for pid, info in table.items() if info['ppid'] in owned}
        if extra <= owned:
            break
        owned |= extra
    result = [info for pid, info in table.items() if pid in owned]
    known.update({p['pid']: p['start_ticks'] for p in result})
    return result


def leader_exited(proc):
    # WNOWAIT keeps the leader PID/PGID reserved until all workers are gone.
    return os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None


def stop_owned(proc, leader, existing_children, known):
    actions = []
    for sig, grace in ((signal.SIGTERM, 2.0), (signal.SIGKILL, 5.0)):
        deadline = time.monotonic() + grace
        signalled = set()
        while True:
            live = [p for p in owned_members(leader, existing_children, known) if p['state'] != 'Z']
            if not live:
                return actions
            for member in live:
                identity = (member['pid'], member['start_ticks'])
                if identity in signalled:
                    continue
                try:
                    fd = os.pidfd_open(member['pid'])
                except ProcessLookupError:
                    continue
                try:
                    current = process_info(member['pid'])
                    if current and current['start_ticks'] == member['start_ticks']:
                        try:
                            signal.pidfd_send_signal(fd, sig)
                            actions.append({'pid': member['pid'], 'start_ticks': member['start_ticks'], 'signal': int(sig)})
                        except ProcessLookupError:
                            pass
                finally:
                    os.close(fd)
                signalled.add(identity)
            if time.monotonic() >= deadline:
                break
            time.sleep(0.02)
    raise RuntimeError('owned workers remain after SIGKILL; lock must remain held')



def run(command, cwd, evidence, inputs, outputs, timeout, rss_cap, reserve,
        lock=DEFAULT_LOCK, interval=0.1):
    if not command or not all(math.isfinite(v) for v in (timeout, rss_cap, reserve, interval)) or interval <= 0 or timeout <= 0 or rss_cap <= 0 or reserve < 2 * GIB:
        raise ValueError('command, positive limits, and at least 2 GiB Linux reserve required')
    cwd = Path(cwd).resolve(strict=True)
    evidence = Path(evidence).resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    attempt = evidence / (dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%S') + '-' + uuid.uuid4().hex)
    attempt.mkdir()
    record = {'schema': 1, 'started_utc': utc(), 'command': command, 'cwd': str(cwd),
              'runner_sha256': sha(__file__), 'full_port_complete': False,
              'proof_acceptance': False, 'scope': 'command execution evidence only',
              'policy': {'timeout_seconds': timeout, 'rss_cap_bytes': rss_cap,
                         'reserve_bytes': reserve, 'sampling_seconds': interval,
                         'admission': 'headroom >= RSS cap + reserve',
                         'live': 'headroom >= reserve; summed process-group RSS <= cap',
                         'warning': 'sampling is not an allocation reservation or hard cgroup limit'},
              'status': 'not_started', 'exit_code': None, 'failure': None}
    proc = leader = guard = None
    known = {}
    existing_children = set()
    cleanup_complete = True
    started = time.monotonic()
    try:
        source_paths = [Path(p).resolve(strict=True) for p in inputs]
        output_paths = [Path(p).resolve() for p in outputs]
        if len(set(output_paths)) != len(output_paths) or any(p.exists() for p in output_paths):
            raise RuntimeError('outputs must be distinct absent files; refusing stale artifacts')
        input_hashes = _input_sha256(source_paths)
        executable = Path(command[0]).resolve(strict=True)
        record['executable'] = {'path': str(executable), 'sha256': sha(executable)}
        record['inputs'] = input_hashes
        record['expected_outputs'] = [str(p) for p in output_paths]
        exclusive_json(attempt / 'request.json', record)
        lock = Path(lock)
        lock.parent.mkdir(parents=True, exist_ok=True)
        guard = lock.open('a')
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        initial = memory_sample()
        exclusive_json(attempt / 'admission.json', initial)
        if initial['effective_headroom_bytes'] < rss_cap + reserve:
            record['status'] = 'admission_refused'
            raise RuntimeError('insufficient measured headroom for cap plus reserve')
        record['minimum_headroom_bytes'] = initial['effective_headroom_bytes']
        record['sampled_peak_group_rss_bytes'] = 0
        enable_subreaper()
        existing_children = {pid for pid, p in all_processes().items() if p['ppid'] == os.getpid()}
        if existing_children:
            raise RuntimeError('runner requires a dedicated process without existing child processes')
        with (attempt / 'command.log').open('xb') as log, (attempt / 'samples.jsonl').open('x') as samples:
            cleanup_complete = False
            proc = subprocess.Popen(command, cwd=cwd, stdout=log, stderr=subprocess.STDOUT,
                                    stdin=subprocess.DEVNULL, start_new_session=True)
            leader = process_info(proc.pid)
            if leader is None or leader['pgrp'] != proc.pid:
                raise RuntimeError('could not establish new job process-group identity')
            record['leader'] = leader
            record['status'] = 'running'
            while not leader_exited(proc):
                mem = memory_sample()
                members = owned_members(leader, existing_children, known)
                if any(p['pgrp'] != proc.pid for p in members):
                    raise RuntimeError('job escaped its process group')
                rss = sum(p['rss_bytes'] for p in members)
                record['sampled_peak_group_rss_bytes'] = max(record['sampled_peak_group_rss_bytes'], rss)
                record['minimum_headroom_bytes'] = min(record['minimum_headroom_bytes'], mem['effective_headroom_bytes'])
                sample = {'memory': mem, 'members': members, 'elapsed_seconds': time.monotonic() - started}
                samples.write(json.dumps(sample, sort_keys=True) + '\n')
                samples.flush()
                violation = None
                if mem['effective_headroom_bytes'] < reserve:
                    violation = 'live memory reserve'
                if rss > rss_cap:
                    violation = 'process-group RSS cap'
                if time.monotonic() - started > timeout:
                    violation = 'wall time cap'
                if violation:
                    record['status'] = 'resource_stopped'
                    raise RuntimeError(violation)
                time.sleep(interval)
            members = owned_members(leader, existing_children, known)
            if any(p['state'] != 'Z' for p in members):
                raise RuntimeError('leader exited with live workers')
            record['exit_code'] = proc.wait()
            cleanup_complete = True
            log.flush()
            os.fsync(log.fileno())
            samples.flush()
            os.fsync(samples.fileno())
        if record['exit_code'] != 0:
            record['status'] = 'command_failed'
            raise RuntimeError('nonzero command exit')
        if _input_sha256(map(Path, input_hashes)) != input_hashes:
            raise RuntimeError('input changed during execution')
        if sha(executable) != record['executable']['sha256']:
            raise RuntimeError('executable changed during execution')
        record['outputs'] = {str(p): sha(p) for p in output_paths}
        final_memory = memory_sample()
        exclusive_json(attempt / 'final-memory.json', final_memory)
        if len(initial['cgroups']) != len(final_memory['cgroups']):
            raise RuntimeError('cgroup ancestry changed')
        for before, after in zip(initial['cgroups'], final_memory['cgroups']):
            if before['path'] != after['path']:
                raise RuntimeError('cgroup ancestry changed')
            for counter in ('oom', 'oom_kill'):
                if after['events'].get(counter, 0) > before['events'].get(counter, 0):
                    raise RuntimeError('cgroup OOM observed during run')
        record['status'] = 'command_passed_not_proof_accepted'
    except BaseException as exc:
        record['failure'] = f'{type(exc).__name__}: {exc}'
        if proc is not None and leader is not None and not cleanup_complete:
            record['stop_action'] = stop_owned(proc, leader, existing_children, known)
            record['exit_code'] = proc.wait()
            cleanup_complete = True
        if record['status'] in ('running', 'not_started'):
            record['status'] = 'runner_failed'
    finally:
        if proc is not None and not cleanup_complete:
            # Fail closed: retain the exclusive lock while workers survive.
            # Never return to the caller or admit another command in this state.
            while True:
                try:
                    if leader is None:
                        leader = process_info(proc.pid)
                    if leader is not None:
                        record['emergency_stop'] = stop_owned(proc, leader, existing_children, known)
                        record['exit_code'] = proc.wait()
                    cleanup_complete = True
                    break
                except (OSError, RuntimeError):
                    time.sleep(0.1)
        for pid, start_ticks in known.items():
            current = process_info(pid)
            if current and current['ppid'] == os.getpid() and current['start_ticks'] == start_ticks:
                try:
                    os.waitpid(pid, os.WNOHANG)
                except ChildProcessError:
                    pass
        record['finished_utc'] = utc()
        record['elapsed_seconds'] = time.monotonic() - started
        record['children_peak_rss_kib'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        record['children_peak_scope'] = 'Linux cumulative child rusage for this runner process'
        for path in attempt.iterdir():
            if path.is_file():
                with path.open('rb') as stream:
                    os.fsync(stream.fileno())
        record['evidence_files'] = {p.name: sha(p) for p in attempt.iterdir() if p.is_file()}
        exclusive_json(attempt / 'receipt.json', record)
        # Files are immutable by convention plus read-only mode, not an OS trust boundary.
        for path in attempt.iterdir():
            if path.is_file():
                path.chmod(0o444)
        directory_fd = os.open(attempt, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
        if guard is not None:
            guard.close()
    return attempt, record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cwd', type=Path, required=True)
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--input', action='append', default=[], type=Path)
    parser.add_argument('--output', action='append', default=[], type=Path)
    parser.add_argument('--timeout', type=float, required=True)
    parser.add_argument('--rss-gib', type=float, required=True)
    parser.add_argument('--reserve-gib', type=float, default=2)
    parser.add_argument('--lock', type=Path, default=DEFAULT_LOCK)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    def interrupted(signum, frame):
        raise InterruptedError(f'received signal {signum}')
    signal.signal(signal.SIGTERM, interrupted)
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    attempt, record = run(command, args.cwd, args.evidence, args.input, args.output,
                          args.timeout, int(args.rss_gib * GIB), int(args.reserve_gib * GIB), args.lock)
    print(json.dumps({'attempt': str(attempt), 'status': record['status'], 'failure': record['failure']}))
    return 0 if record['status'] == 'command_passed_not_proof_accepted' else 1


if __name__ == '__main__':
    sys.exit(main())
