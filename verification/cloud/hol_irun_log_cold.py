"""Reversible storage for just the failed command 139 of hol-rows-568-715-v1.

Run from the checkout root while all proof jobs, reviewers and storage work
are idle. Publish the plan under the fixed MANIFEST path before retirement.
By default retire and restore only report the eligible byte count.
"""
import argparse
from contextlib import ExitStack
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

import hol_log_cold as cold
from hol_log_cold import canonical, digest, directory, Inputs, require, stream_sha

NAME = 'hol-rows-568-715-v1'
ATTEMPT = '20261217T092931-9f28502c28bf4847b19371ffc80d801d'
RUNTIME = Path('evidence') / ATTEMPT
ARCHIVE = 'build.tar.zst'
FOLDER = cold.EVIDENCE / NAME
MANIFEST = cold.EVIDENCE / 'hol-log-storage-v6/manifest.json'
NATIVE = Path('/workspace/.proof-native')
LOCK = Path('/workspace/.proof-linux/proof.lock')
HELPER = '78debf0d35ba4ed866f75c11ede782ccc117fa0a270a1b01c30bebdf5ce014b1'
RESULT = 'ae7b4a3f1fc28838771af5d9777f908b339cc2c9e37c06b071328099ab7e0fa1'
RECEIPT = '1f848e4e4aeb574f6b793ee6953a6e61588aa1757c346154324b224f2c63b6c2'
LOG_SHA = '846d2d12f84a66a4a1b7d129527a3750b52c8699f6d0a47f328d4c51f2e1ce26'
LOG_BYTES = 558177934
ARCHIVE_BYTES = 14354056
MEMBERS = 3134
RUNNER = '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586'
PINS = {
    ARCHIVE: '64873265335dcf7c89984b368fbebfb3a2bf33b1a76d2059e69ac12fff4bde1c',
    ARCHIVE + '.sha256': '101b4e8fd1a5da74d2f03586b8bf56d2ba51e28b44a288433fddd750e1d77ae5',
    'driver-start.json': '3eec92551c68f3f77bc992344048f0260dc495865efc21a4243974655d8c719e',
    'driver-exit.json': '9a4176104bc947dca15d036294284ac86ced1e48d1256569d88d036532cc2938',
    'launch-tool-return.json': '30386eebfcdd3947279f8c80d8ec29995118e81ec6e0b4215ddd5731a96292b1',
    'terminal-tool-return.json': 'f2298afef85034fb15466849d0ad5b82fcc8670198d1b4ba26f00987fdb93529',
    'inspect-start.log': '04648f51dd19379a0de940203963791124f7158be58ec20ba67137b474316e4f',
    'inspect-failure.log': 'e44338a3a661bde75bea4b6bdd3617fb0e23b0f75f4f124b7f428c8b1dd422dd',
    'verify-archive.log': 'c31e18c10ab594d22e6d9ee52eba7839de1e9d7f09ff0eb1adaedab57d255cb3',
}
REQUEST = '9684df2961ee5022e52dba6c69418940a11b16fa50b221e87b87fc6a4f4cb228'
ADMISSION = '8ed6a58cb48e4f070bf7230dee716ab0c08a3214d3e097255e060ac3af9c9b50'
FLAGS = dict(full_port_complete=False, proof_acceptance=False)


def publication(files, repo):
    raw = {}
    archive = files.open(repo / FOLDER / ARCHIVE)[1]
    require(os.fstat(archive.fileno()).st_size == ARCHIVE_BYTES, 'archive length')
    for name, pin in PINS.items():
        rel = FOLDER / name
        if name == ARCHIVE:
            actual = stream_sha(archive)
        else:
            raw[name] = files.read(repo / rel)
            actual = digest(raw[name])
        require(pin == actual, 'wrong published ' + name)
        cold.git_bytes(repo, rel, pin)
    require(raw[ARCHIVE + '.sha256'] == f"{PINS[ARCHIVE]}  {FOLDER / ARCHIVE}\n".encode(), 'wrong sidecar')
    driver = json.loads(raw['driver-exit.json'])
    require(driver['kind'] == 'linux-driver-waitpid' and driver['result_sha256'] == RESULT
            and driver['exit_code'] == 1 and driver['wait_status'] == 256 and driver['signal'] is None
            and driver['launch_sha256'] == PINS['driver-start.json']
            and driver['launch_tool_sha256'] == PINS['launch-tool-return.json']
            and all(driver[k] is False for k in FLAGS), 'unexpected driver exit')
    return archive


def verify_failure(build, result, receipt):
    rows = result['commands']
    require((result['first'], result['last']) == (568, 715) and result['status'] == 'incomplete'
            and all(doc[k] is False for doc in (result, receipt) for k in FLAGS)
            and len(rows) == 139 and all(r['status'] == 'command_passed_not_proof_accepted'
                                        for r in rows[:-1]), 'unexpected result')
    last = rows[-1]
    require(last['label'] == 'ocamlrun' and last['attempt'] == str(build / RUNTIME)
            and last['status'] == receipt['status'] == 'command_failed'
            and last['runner_sha256'] == receipt['runner_sha256'] == RUNNER
            and last['receipt_sha256'] == RECEIPT
            and last['cwd'] == receipt['cwd'] == str(build)
            and last['command'] == receipt['command']
            and not last['outputs'] and not receipt.get('outputs')
            and receipt['exit_code'] == 2 and receipt['failure'] == 'RuntimeError: nonzero command exit'
            and len(receipt['inputs']) == 6650 and result['inputs'] == receipt['inputs'],
            'unexpected terminal receipt')
    items = receipt['evidence_files']
    require(items == {'command.log': LOG_SHA, 'admission.json': ADMISSION, 'request.json': REQUEST,
                      'samples.jsonl': items['samples.jsonl']}, 'wrong runtime files')
    return {'knot-result.json': RESULT, str(RUNTIME / 'receipt.json'): RECEIPT,
            **{str(RUNTIME / k): h for k, h in items.items()}}


def evidence(files, build):
    result = files.read(build / 'knot-result.json')
    receipt = files.read(build / RUNTIME / 'receipt.json')
    require(digest(result) == RESULT and digest(receipt) == RECEIPT, 'changed live failure records')
    expected = verify_failure(build, json.loads(result), json.loads(receipt))
    for item in ('request.json', 'admission.json', 'samples.jsonl'):
        path = RUNTIME / item
        require(stream_sha(files.open(build / path)[1]) == expected[str(path)], 'changed live ' + item)
    return expected


def compare(tar, build, expected, live, output=None):
    """No filesystem path is derived from archive data. Accept just one root."""
    seen, found = set(), set()
    top = None
    roots = ('.', NAME, '.proof-native/' + NAME, str(build).lstrip('/'))
    for member in tar:
        path = member.name
        if path.startswith('./'):
            path = path[2:]
        if top is None:
            require(member.isdir() and path in roots, 'wrong archive root')
            top = '' if path == '.' else path + '/'
            key = '.'
        else:
            require(path.startswith(top), 'mixed archive roots')
            key = path[len(top):]
            require(not set(key.split('/')) & {'', '..', '.'}, 'unsafe member')
        require(key not in seen and (member.isdir() or member.type in (tarfile.REGTYPE, tarfile.AREGTYPE))
                and not member.issparse(), 'duplicate or linked member')
        seen.add(key)
        if key not in expected:
            continue
        require(member.isfile(), 'non-file evidence')
        found.add(key)
        is_log = key == str(RUNTIME / cold.LOG)
        if is_log:
            require(member.size == LOG_BYTES, 'wrong log size')
            log_member = member.name
        h = hashlib.sha256()
        with tar.extractfile(member) as stream:
            for chunk in iter(lambda: stream.read(cold.BLOCK), b''):
                h.update(chunk)
                if is_log:
                    if live is not None:
                        require(live.read(len(chunk)) == chunk, 'different live log')
                    if output is not None:
                        require(output.write(chunk) == len(chunk), 'short restore write')
        require(h.hexdigest() == expected[key], 'wrong archived ' + key)
    require(len(seen) == MEMBERS and found == set(expected), 'wrong inventory or missing evidence')
    require(live is None or live.read(1) == b'', 'extra live bytes')
    return log_member


def inspect(archive, build, expected, live, output=None):
    archive.seek(0)
    with subprocess.Popen(['/usr/bin/zstd', '-qdc'], stdin=archive, stdout=subprocess.PIPE,
                          env={'PATH': '/usr/bin:/bin'}) as job:
        with tarfile.open(fileobj=job.stdout, mode='r|', bufsize=cold.BLOCK) as tar:
            member = compare(tar, build, expected, live, output)
        # Drain to the physical end. A bad frame checksum or late read error must fail.
        while job.stdout.read(cold.BLOCK):
            pass
        require(job.wait() == 0, 'zstd failed')
    return member



def attrs(stream):
    fd = stream.fileno()
    require(not os.listxattr(fd), 'unsupported extended attributes or ACL')
    s = os.fstat(fd)
    return dict(cold.metadata(stream), uid=s.st_uid, gid=s.st_gid)


def restore(archive, build, expected, parent, metadata, files):
    # Unnamed staging on the destination filesystem. No replacing rename or extraction.
    fd = os.open('.', os.O_RDWR | os.O_TMPFILE, 0o600, dir_fd=parent)
    with os.fdopen(fd, 'w+b') as out:
        inspect(archive, build, expected, None, out)
        out.seek(0)
        require(stream_sha(out) == LOG_SHA, 'restore readback failed')
        os.fchmod(fd, metadata['mode'])
        os.utime(fd, ns=(metadata['atime_ns'], metadata['mtime_ns']))
        os.fsync(fd)
        require(attrs(out) == metadata, 'restored metadata differs')
        files.recheck()
        os.link(f'/proc/self/fd/{fd}', cold.LOG, dst_dir_fd=parent, follow_symlinks=True)
        os.fsync(parent)


def operation(repo, native, action, pin=None, apply=False):
    require(action in ('plan', 'verify', 'retire', 'restore')
            and (action == 'plan') == (pin is None)
            and (not apply or action in ('retire', 'restore')), 'unsupported arguments')
    require(sha_helper() == HELPER, 'wrong recovery helper')
    build = native / NAME
    with ExitStack() as stack:
        files = Inputs(stack)
        guard = files.open(LOCK)[1]
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(stack.enter_context(directory(native)), fcntl.LOCK_EX | fcntl.LOCK_NB)
        if action != 'plan':
            raw = files.read(repo / MANIFEST)
            require(digest(raw) == pin, 'manifest hash')
            cold.git_bytes(repo, MANIFEST, pin)
            prior = json.loads(raw)['metadata']
        archive = publication(files, repo)
        expected = evidence(files, build)
        parent, live = files.open(build / RUNTIME / cold.LOG, optional_log=True)
        siblings = {Path(k).name for k in expected if Path(k).parent == RUNTIME}
        if live is None:
            siblings.remove(cold.LOG)
        require(set(os.listdir(parent)) == siblings, 'changed runtime directory inventory')
        parent_time = os.fstat(parent).st_mtime_ns
        if action != 'plan':
            saved_time = json.loads(raw)['directory_mtime_ns']
            require(type(saved_time) is int and 0 <= saved_time < 2**63, 'invalid directory time')
            require(parent_time == saved_time or action == 'restore', 'changed directory, restore first')
        else:
            saved_time = parent_time
        if live is not None:
            fcntl.flock(live, fcntl.LOCK_EX | fcntl.LOCK_NB)
            metadata = attrs(live)
            if action != 'plan':
                # A separate historical reader may have advanced only the atime.
                metadata['atime_ns'] = prior['atime_ns']
        else:
            require(action != 'plan', 'cannot plan a missing working copy')
            metadata = prior
        require(set(metadata) == {'mode', 'atime_ns', 'mtime_ns', 'uid', 'gid'}
                and all(type(n) is int and 0 <= n < 2**63 for n in metadata.values())
                and metadata['mode'] == 0o444 and metadata['uid'] == os.geteuid()
                and metadata['gid'] == os.getegid() and os.fstat(parent).st_gid == metadata['gid'],
                'incompatible owner, group, mode or timestamp')
        member = inspect(archive, build, expected, live)
        require(parent_time == os.fstat(parent).st_mtime_ns, 'changed attempt directory')
        plan = dict(schema='failed_irun_log_v1', name=NAME, attempt=ATTEMPT, log_sha256=LOG_SHA,
                    size=LOG_BYTES, metadata=metadata, member=member, archive_sha256=PINS[ARCHIVE],
                    directory_mtime_ns=saved_time, inventory_count=MEMBERS, helper_sha256=HELPER,
                    evidence_sha256=expected,
                    published_sha256=PINS, **FLAGS)
        files.recheck()
        if action == 'plan':
            return plan
        require(raw == canonical(plan), 'manifest differs from verified evidence')
        change = (action == 'retire' and live is not None or action == 'restore' and live is None)
        repair_directory = action == 'restore' and saved_time != parent_time
        if change and apply:
            if action == 'retire':
                files.recheck()
                os.unlink(cold.LOG, dir_fd=parent)
                os.fsync(parent)
            else:
                restore(archive, build, expected, parent, metadata, files)
        if apply and (change or repair_directory):
            after = siblings - {cold.LOG} if action == 'retire' else siblings | {cold.LOG}
            require(set(os.listdir(parent)) == after, 'unexpected directory contents')
            os.utime(parent, ns=(os.fstat(parent).st_atime_ns, saved_time))
            os.fsync(parent)
            require(os.fstat(parent).st_mtime_ns == saved_time, 'directory time did not persist')
        return dict(action=action, applied=apply, manifest_sha256=pin, name=NAME,
                    directory_repair=repair_directory,
                    initially_present=live is not None, change_bytes=LOG_BYTES if change else 0, **FLAGS)


def sha_helper():
    return digest(Path(cold.__file__).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True, dest='action')
    commands.add_parser('plan')
    for mode in ('verify', 'retire', 'restore'):
        p = commands.add_parser(mode)
        p.add_argument('--sha256', dest='pin', required=True)
        if mode != 'verify':
            p.add_argument('--apply', action='store_true')
    report = operation(Path.cwd(), NATIVE, **vars(parser.parse_args()))
    sys.stdout.buffer.write(canonical(report))


if __name__ == '__main__':
    main()
