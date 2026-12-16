"""Record Linux waitpid evidence for an unchanged proof driver. Run from the repo.

Insert verification/cloud/driver_exit.py immediately before the driver filename
in the existing Python -B -u command. Use exec, with no shell redirection.
This program owns driver.log. The caller retains the real tool returns.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
NATIVE = Path('/workspace/.proof-native')
MONITOR = 'verification/cloud/driver_exit.py'
RESULT = {'verification/cloud/rocq_incremental.py': 'result.json',
          'verification/cloud/hol_knot_extension.py': 'knot-result.json'}
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def publish(path, fields):
    """Publish only complete JSON, without replacing a preexisting file."""
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write((json.dumps(fields, sort_keys=True, indent=2) + '\n').encode())
        tmp.flush()
        os.fsync(tmp.fileno())
    try:
        os.link(tmp.name, path)
        fd = os.open(path.parent, os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        os.unlink(tmp.name)


def request(argv):
    need(Path.cwd() == ROOT and argv[:3] == [sys.executable, '-B', '-u']
         and len(argv) > 4 and argv[3] in RESULT, 'wrong cwd, interpreter, flags or driver')
    need(argv.count('--build') == 1 and argv[-1] != '--build' and
         not any(s.startswith(('--build=', '--check')) or s.split('=')[0] in
                 ('--b', '--bu', '--bui', '--buil') for s in argv), 'expected one build')
    if argv[3].endswith('/hol_knot_extension.py'):
        need('--execute' in argv, 'HOL execution only')
    raw = argv[argv.index('--build') + 1]
    build = Path(raw)
    need(build.parent == NATIVE and re.fullmatch(r'[a-z][a-z0-9-]*', build.name)
         and str(build) == raw and build.resolve() == build, 'unexpected build path')
    folder = ROOT / 'verification/cloud/evidence' / build.name
    need(folder.is_dir() and folder.resolve() == folder, 'missing or aliased evidence directory')
    for src in (argv[3], MONITOR):
        need((ROOT / src).resolve(strict=True) == ROOT / src, 'aliased source')
    return folder, build / RESULT[argv[3]], dict(
        argv=argv, cwd=str(ROOT), interpreter_sha256=digest(Path(argv[0])),
        driver_sha256=digest(ROOT / argv[3]), monitor_sha256=digest(ROOT / MONITOR))


def status(raw):
    need(type(raw) is int and 0 <= raw <= 65535 and
         ((os.WIFEXITED(raw) and raw % 256 == 0)
          or (raw < 256 and os.WIFSIGNALED(raw))), 'no final child status')
    return dict(wait_status=raw,
                exit_code=os.WEXITSTATUS(raw) if os.WIFEXITED(raw) else None,
                signal=os.WTERMSIG(raw) if os.WIFSIGNALED(raw) else None)


def run(argv):
    folder, result, expected = request(argv)
    start, finish, log = [folder / n for n in ('driver-start.json', 'driver-exit.json', 'driver.log')]
    need(not any(os.path.lexists(p) for p in (start, finish, log, result.parent)), 'attempt in use')
    with log.open('xb') as out:
        actions = [(os.POSIX_SPAWN_DUP2, out.fileno(), fd) for fd in (1, 2)]
        pid = os.posix_spawn(argv[0], argv, os.environ, file_actions=actions)
        try:
            publish(start, dict(kind='linux-driver-start', observed_utc=utc(),
                                monitor_pid=os.getpid(), driver_pid=pid, **expected, **FLAGS))
            launch_hash = digest(start)
        finally:
            child, raw = os.waitpid(pid, 0)
            observed = utc()
        need(child == pid, 'wrong child')
        os.fsync(out.fileno())
        need(os.path.samestat(os.fstat(out.fileno()), log.lstat()), 'log replaced')
    code = status(raw)
    # The real tool launch record is written asynchronously by the supervisor.
    # Its absence on a quick failure cannot prevent recording waitpid.
    tool = folder / 'launch-tool-return.json'
    publish(finish, dict(kind='linux-driver-waitpid', observed_utc=observed,
                         monitor_pid=os.getpid(), driver_pid=pid, launch_sha256=launch_hash,
                         launch_tool_sha256=digest(tool) if tool.is_file() else None,
                         log_sha256=digest(log), result_sha256=digest(result) if result.is_file() else None,
                         **code, **FLAGS))
    return code['exit_code'] if code['signal'] is None else 128 + code['signal']


def verify(argv):
    """Bind to an independently expected argv and the actual launch tool return."""
    folder, result, expected = request(argv)
    start_path = folder / 'driver-start.json'
    start = json.loads(start_path.read_bytes())
    end = json.loads((folder / 'driver-exit.json').read_bytes())
    tool_path = folder / 'launch-tool-return.json'
    tool = json.loads(tool_path.read_bytes())
    cmd = 'exec ' + shlex.join(argv[:3] + [MONITOR] + argv[3:])
    need(tool['tool'] == 'exec_command' and tool['arguments']['cmd'] == cmd
         and tool['arguments']['workdir'] == str(ROOT), 'different launch')
    session = tool['result'].get('session_id')
    need(type(session) is int and session > 0 and 'exit_code' not in tool['result'], 'no live launch')
    ids = {k: start[k] for k in ('monitor_pid', 'driver_pid')}
    need(all(type(n) is int and n > 0 for n in ids.values()) and len(set(ids.values())) == 2, 'bad PIDs')
    before, after = [datetime.fromisoformat(d['observed_utc']) for d in (start, end)]
    need(before.tzinfo == after.tzinfo == timezone.utc and before <= after, 'observation order')
    need(start == dict(kind='linux-driver-start', observed_utc=start['observed_utc'],
                       **expected, **ids, **FLAGS), 'start mismatch')
    need(end == dict(kind='linux-driver-waitpid', observed_utc=end['observed_utc'],
                     launch_tool_sha256=digest(tool_path),
                     launch_sha256=digest(start_path), log_sha256=digest(folder / 'driver.log'),
                     result_sha256=digest(result) if result.is_file() else None,
                     **status(end['wait_status']), **ids, **FLAGS), 'exit mismatch')
    terminal = folder / 'terminal-tool-return.json'
    if terminal.exists():
        response = json.loads(terminal.read_bytes())
        expected_code = end['exit_code'] if end['signal'] is None else 128 + end['signal']
        need(response['tool'] == 'write_stdin' and response['arguments']['session_id'] == session
             and type(response['result']['exit_code']) is int
             and response['result']['exit_code'] == expected_code, 'terminal mismatch')
    return end


if __name__ == '__main__':
    need(sys.orig_argv[:4] == [sys.executable, '-B', '-u', MONITOR], 'unexpected monitor command')
    sys.exit(run(sys.orig_argv[:3] + sys.argv[1:]))
