"""Reversible storage for command 139 of two failed IRUN replays.

The default is v1 (row 568). Specify --generation 2 before the action for v2 (row 603).

Run from the checkout root while all proof jobs, reviewers and storage work
are idle. Publish the plan under the fixed MANIFEST path before retirement.
By default retire and restore only report the eligible byte count.
"""
import argparse
from contextlib import ExitStack
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from typing import NamedTuple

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


class Case(NamedTuple):
    name: str
    attempt: str
    manifest: Path
    result: str
    receipt: str
    log_sha: str
    log_bytes: int
    archive_bytes: int
    inputs: int
    request: str
    admission: str
    pins: dict

    @property
    def runtime(self):
        return Path('evidence') / self.attempt


# Independent row 603 failure. Never derive the build, attempt or hashes
# from a live folder, a manifest or a user-supplied path.
V2 = Case(
    'hol-rows-568-715-v2', '20261217T102841-e06dc75aa3134edfa21c07896c7a8eec',
    cold.EVIDENCE / 'hol-log-storage-v7/manifest.json',
    'a10d6cfdc71fdf67aa12d8069767395936d39649c8d3a6a9ed54602d8f3a8591',
    'a068168fe1e005c282c143cb00e292fe6deade425e5265e90d3278a14d8a4822',
    '5630ea67aef7b952811d74b8ec6e99c9f28aeb41875637ba20d595ec53750eb2',
    559206761, 14261753, 6653,
    'ee0f38a7152453c4ae4c67f68eac1350967ed79324b1c7c679c7fa8fb1a1c46e',
    'dd097e97d9adefb756e3f73881a698990a6d596a9f8bf440080a181a16abcf51', {
        ARCHIVE: '8879fdecc7811a09c7a2cc1b90693af5190f9a0c62b6a122742c4f1cbe434660',
        ARCHIVE + '.sha256': 'bae74f2ead15674ca827c44542d22a3ed5af919a052df0d1af18e6a2e72b6b29',
        'driver-start.json': '2345d622e76ec6a69b678bc9a1f749baeb6d77e8c8c34d38f0e5812f917534cb',
        'driver-exit.json': 'e0f243159095d4afe3e9d078406f9610505db1138d4376290c47a08f58e6569c',
        'launch-tool-return.json': '97436b5ceddf63d702d03a1e1403d0fea951f6b17edfd7da0140314ba7370354',
        'terminal-tool-return.json': 'deaaf5b54b664fd69ff1ccd2a55ef6a0022017b98e559967d74a6d68919dd517',
        'inspect-start.log': '639d1b7873fd9c9f2a7af9a13c7590d7d374afde7fdd9833cb2c9ce4acbae3ed',
        'inspect-failure.log': '3d787f531d18cb0db7216f0ac327a279e6a0e166755c9498747a3c401d24c801',
        'verify-archive.log': 'a1bf4422decd57ccc59c5ba24f7eaa995b46b091ee113dcc53a46ac39724d932',
        'request.gz': '3632d36286edba977f8c36e34d62bd7f916869df285ac20781c46534275a287e',
        'admission.gz': '82ef8c3648a7e2a3159888a87e713c69b9b0b39d270f77cbeb85461581c50f45',
        'verify-driver.log': '3bc4482f53430999c7b126e6894415dc8a49f3eb9f0835438c50f7dc1169fcdd',
        'driver.log': '12683467a5b505f9f15bf3d55b9628b718af4e39287b99ab376c1fb0ec3be31b',
    })


def reviewed(name):
    if name == V2.name:
        return V2
    require(name == NAME, 'unreviewed build')
    return Case(NAME, ATTEMPT, MANIFEST, RESULT, RECEIPT, LOG_SHA, LOG_BYTES,
                ARCHIVE_BYTES, 6650, REQUEST, ADMISSION, PINS)


def publication(files, repo, build_name=NAME):
    case = reviewed(build_name)
    folder = cold.EVIDENCE / case.name
    raw = {}
    archive = files.open(repo / folder / ARCHIVE)[1]
    require(os.fstat(archive.fileno()).st_size == case.archive_bytes, 'archive length')
    for name, pin in case.pins.items():
        rel = folder / name
        if name == ARCHIVE:
            actual = stream_sha(archive)
        else:
            raw[name] = files.read(repo / rel)
            actual = digest(raw[name])
        require(pin == actual, 'wrong published ' + name)
        cold.git_bytes(repo, rel, pin)
    require(raw[ARCHIVE + '.sha256'] == f"{case.pins[ARCHIVE]}  {folder / ARCHIVE}\n".encode(), 'wrong sidecar')
    driver = json.loads(raw['driver-exit.json'])
    require(driver['kind'] == 'linux-driver-waitpid' and driver['result_sha256'] == case.result
            and driver['exit_code'] == 1 and driver['wait_status'] == 256 and driver['signal'] is None
            and driver['launch_sha256'] == case.pins['driver-start.json']
            and driver['launch_tool_sha256'] == case.pins['launch-tool-return.json']
            and all(driver[k] is False for k in FLAGS), 'unexpected driver exit')
    if case is V2:
        launch = json.loads(raw['launch-tool-return.json'])
        terminal = json.loads(raw['terminal-tool-return.json'])
        require(driver['log_sha256'] == case.pins['driver.log']
                and terminal['tool'] == 'write_stdin' and terminal['result']['exit_code'] == 1
                and terminal['arguments']['session_id'] == launch['result']['session_id']
                and digest(gzip.decompress(raw['request.gz'])) == case.request
                and digest(gzip.decompress(raw['admission.gz'])) == case.admission,
                'unexpected retry checkpoint or terminal response')
    return archive


def verify_failure(build, result, receipt):
    case = reviewed(build.name)
    rows = result['commands']
    require((result['first'], result['last']) == (568, 715) and result['status'] == 'incomplete'
            and all(doc[k] is False for doc in (result, receipt) for k in FLAGS)
            and len(rows) == 139 and all(r['status'] == 'command_passed_not_proof_accepted'
                                        for r in rows[:-1]), 'unexpected result')
    last = rows[-1]
    require(last['label'] == 'ocamlrun' and last['attempt'] == str(build / case.runtime)
            and last['status'] == receipt['status'] == 'command_failed'
            and last['runner_sha256'] == receipt['runner_sha256'] == RUNNER
            and last['receipt_sha256'] == case.receipt
            and last['cwd'] == receipt['cwd'] == str(build)
            and last['command'] == receipt['command']
            and not last['outputs'] and not receipt.get('outputs')
            and receipt['exit_code'] == 2 and receipt['failure'] == 'RuntimeError: nonzero command exit'
            and len(receipt['inputs']) == case.inputs and result['inputs'] == receipt['inputs'],
            'unexpected terminal receipt')
    items = receipt['evidence_files']
    require(items == {'command.log': case.log_sha, 'admission.json': case.admission, 'request.json': case.request,
                      'samples.jsonl': items['samples.jsonl']}, 'wrong runtime files')
    return {'knot-result.json': case.result, str(case.runtime / 'receipt.json'): case.receipt,
            **{str(case.runtime / k): h for k, h in items.items()}}


def evidence(files, build):
    case = reviewed(build.name)
    result = files.read(build / 'knot-result.json')
    receipt = files.read(build / case.runtime / 'receipt.json')
    require(digest(result) == case.result and digest(receipt) == case.receipt, 'changed live failure records')
    expected = verify_failure(build, json.loads(result), json.loads(receipt))
    for item in ('request.json', 'admission.json', 'samples.jsonl'):
        path = case.runtime / item
        require(stream_sha(files.open(build / path)[1]) == expected[str(path)], 'changed live ' + item)
    return expected


def compare(tar, build, expected, live, output=None):
    """No filesystem path is derived from archive data. Accept just one root."""
    case = reviewed(build.name)
    seen, found = set(), set()
    top = None
    roots = ('.', case.name, '.proof-native/' + case.name, str(build).lstrip('/'))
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
        is_log = key == str(case.runtime / cold.LOG)
        if is_log:
            require(member.size == case.log_bytes, 'wrong log size')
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
    case = reviewed(build.name)
    fd = os.open('.', os.O_RDWR | os.O_TMPFILE, 0o600, dir_fd=parent)
    with os.fdopen(fd, 'w+b') as out:
        inspect(archive, build, expected, None, out)
        out.seek(0)
        require(stream_sha(out) == case.log_sha, 'restore readback failed')
        os.fchmod(fd, metadata['mode'])
        os.utime(fd, ns=(metadata['atime_ns'], metadata['mtime_ns']))
        os.fsync(fd)
        require(attrs(out) == metadata, 'restored metadata differs')
        files.recheck()
        os.link(f'/proc/self/fd/{fd}', cold.LOG, dst_dir_fd=parent, follow_symlinks=True)
        os.fsync(parent)


def operation(repo, native, action, pin=None, apply=False, generation=1):
    require(action in ('plan', 'verify', 'retire', 'restore')
            and (action == 'plan') == (pin is None)
            and (not apply or action in ('retire', 'restore')), 'unsupported arguments')
    require(type(generation) is int and generation in (1, 2), 'unreviewed generation')
    case = reviewed(NAME if generation == 1 else V2.name)
    require(sha_helper() == HELPER, 'wrong recovery helper')
    build = native / case.name
    with ExitStack() as stack:
        files = Inputs(stack)
        guard = files.open(LOCK)[1]
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(stack.enter_context(directory(native)), fcntl.LOCK_EX | fcntl.LOCK_NB)
        if action != 'plan':
            raw = files.read(repo / case.manifest)
            require(digest(raw) == pin, 'manifest hash')
            cold.git_bytes(repo, case.manifest, pin)
            prior = json.loads(raw)['metadata']
        archive = publication(files, repo, case.name)
        expected = evidence(files, build)
        parent, live = files.open(build / case.runtime / cold.LOG, optional_log=True)
        siblings = {Path(k).name for k in expected if Path(k).parent == case.runtime}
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
        plan = dict(schema='failed_irun_log_v1', name=case.name, attempt=case.attempt, log_sha256=case.log_sha,
                    size=case.log_bytes, metadata=metadata, member=member, archive_sha256=case.pins[ARCHIVE],
                    directory_mtime_ns=saved_time, inventory_count=MEMBERS, helper_sha256=HELPER,
                    evidence_sha256=expected,
                    published_sha256=case.pins, **FLAGS)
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
        return dict(action=action, applied=apply, manifest_sha256=pin, name=case.name,
                    directory_repair=repair_directory,
                    initially_present=live is not None, change_bytes=case.log_bytes if change else 0, **FLAGS)


def sha_helper():
    return digest(Path(cold.__file__).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generation', type=int, choices=(1, 2), default=1)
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
