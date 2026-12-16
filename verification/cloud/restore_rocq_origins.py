#!/usr/bin/env python3
"""Recover selected Rocq compiler inputs from 4eb8e4144 and optional follow-ups.

The default trial checks a private temporary reconstruction and retains nothing.
--restore publishes only to absent origin paths for rocq_incremental --check-origins.
Shared inputs must match the staged files and marker inventory and are left untouched.
No archived code runs. This script does not verify the compiler or accept a proof.
"""
import argparse
import errno
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import tarfile
import tempfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
EV = ROOT / 'verification/cloud/evidence'
BASE = Path('/workspace/.proof-native')
TARGETS = {'main': ['main-stop-cleanup-v9'],
           'agua': ['x64-linked-checker-v1', 'x64-anonymous-v1', 'agua-checker-reset-guards-v12']}
# SHA256 of sorted lines "relative-archive-path sha256\n" from committed sidecars.
CATALOG = {'main': '546c89dec689008be77ec7bbc3cc1950c104bcb77676cb6df7f89f3f2c8f9255',
           'agua': '1a8fd0a55a9e0387a413bd2a350aaf2c6b4d98141450ff267ae659c752acbe4e'}
MAIN = [f'main-stop-cleanup-v{i}' for i in range(1, 10)]
MORE_MAIN = ['main-stop-acquired-v1', 'main-stop-acquired-v4', 'main-stop-reachable-v1']
MORE_CATALOG = 'e27106d6a887599ba46e2b58cbbb768280c4f9c766d5510851e568ccc63a11c2'
DRIVER = 'agua-loaded-elf-driver-v4'
LINKED = 'agua-elf-linked-queue-v2'
LINKED_INDEX = 'c41bdc764945e1c36baac672ce7a8ec0e86071c66f32b63a721e3312254546ba'
AUDIT_LINKED = 'agua-elf-linked-queue-v3'
AUDIT_PARTIAL = 'agua-guards-and-map-v2'
AUDIT_RETRY = 'agua-guards-and-map-v3'
AUDIT_MIXED = 'agua-guards-and-map-v4'
AUDIT_ORIGINS = (AUDIT_LINKED, AUDIT_MIXED)
# Exact immediate compiler origins in their recorded selection order.
AUDIT_PARENTS = {
    AUDIT_LINKED: (LINKED,),
    AUDIT_PARTIAL: (LINKED,),
    AUDIT_RETRY: (LINKED, AUDIT_PARTIAL),
    AUDIT_MIXED: (AUDIT_RETRY, AUDIT_LINKED),
}
AUDIT_CATALOG = 'ad8093734cd79481f2117f7342dd8dc8d46445819316b823fcf6e5b00129fca3'
AUDIT_DELTA = 'f0247546686f62b0ca92f18431e0cd98fd94edb071b48c7bdb970fe9bf06d496'
QUEUE = 'agua-pending-worker-v2'
QUEUE_PINS = '274d07eb181ac9b130bbe4960048e7cc91a62c25e6a9bed064d801c54f298e5e'
RETRIES = ['agua-loaded-elf-driver-v5', 'agua-loaded-elf-driver-v6']
RETRY_CATALOG = '7bc04adf38d223838cca84c270dc77d654affd4488c28535fc0bc84214200229'
SOURCES = ['agua-source-aborts-v1', 'agua-source-aborts-v2', 'agua-source-pending-v2',
           'agua-source-pending-v3', 'agua-source-pending-v4', 'x64-main-call-v1', 'x64-main-call-v2',
           'agua-pending-verdict-v5', 'agua-pending-verdict-v6', 'agua-pending-verdict-v7',
           'agua-pending-verdict-v8', 'agua-pending-verdict-v9']
SOURCE_CATALOG = 'e580b1f105e2c0334c7fbeac3d5daca14d129257c35605d87db3eb399421deb8'
TIMED_STOPS = {
    SOURCES[8]: 'e2793cdfd72551f94a557c690af20fadec2efc23febdf6b6ae46f0330ea1d89e',
    SOURCES[9]: 'e8008f4fe023e4505b2e410ea20dd235bf14c88ff95ab0ec5f83416716c23cbf',
    SOURCES[10]: 'e0a01e13e7bbaa3821bfc99c6c47a39945b11b57a1e9bc26103d82cf9b78d88a',
}
# Keep the v9 verdict archive pins independent of the later return builds.
MAIN_RETURN = [f'agua-elf-main-return-v{i}' for i in range(1, 6)]
OUTPUT_LOCAL = [f'agua-elf-output-local-v{i}' for i in range(1, 6)]
RETURNS = MAIN_RETURN[:2] + OUTPUT_LOCAL + MAIN_RETURN[2:] + ['agua-elf-service-ret-v1', 'agua-elf-return-trace-v1']
RETURN_CATALOG = '80fd5f9b526d1592b27c7f57a1b09b852abb81f48e2869c8c1187b059d19a0d5'
WORKERS = ['main-stop-race-v2']
WORKER_CATALOG = '05ac0f1c7cb9ad3f95c5b8195117d9fc382c5997e9c08eae5dbd55b179969727'
DRAIN = 'main-stop-install-drain-v1'
DRAIN_CATALOG = '72004d10e435e1cf58ebf11a5afe3b989534a466192e2ddec49d40a4492735da'
# Immediate origin order is part of each build identity. The v1 core attempt
# has no compiler archive. The v4 x64 audit contributes no new compiler output.
ORDERED = 'agua-ordered-workers-v3'
ORDERED_FIRST = 'agua-ordered-workers-v1'
ORDERED_SECOND = 'agua-ordered-workers-v2'
CORE2, CORE3, CORE4 = (f'agua-worker-core-local-v{i}' for i in (2, 3, 4))
READ1, READ2, READ3 = (f'x64-main-read-local-v{i}' for i in (1, 2, 3))
ORDERED_BASE = (*AUDIT_ORIGINS, DRAIN, 'agua-checker-reset-guards-v12')
READ_BASE = (ORDERED_FIRST, AUDIT_MIXED, AUDIT_LINKED, DRAIN)
ORDERED_PARENTS = {
    ORDERED_FIRST: ORDERED_BASE,
    ORDERED_SECOND: (ORDERED_FIRST, *ORDERED_BASE),
    CORE2: (ORDERED_SECOND, ORDERED_FIRST, *ORDERED_BASE),
    CORE3: (CORE2,),
    CORE4: (CORE3,),
    'agua-worker-block-local-v1': (CORE2, ORDERED_SECOND, ORDERED_FIRST, *ORDERED_BASE),
    READ1: READ_BASE,
    READ2: (READ1, *READ_BASE),
    READ3: (READ2,),
    ORDERED: (CORE4, 'agua-worker-block-local-v1', READ3, *ORDERED_BASE),
}
ORDERED_DELTA = 'd61608d202f3764dd63aee17f623fb38b78eae29a4c4c7db1b496f9a61b1555e'
ORDERED_CATALOG = 'b120f18b10507ec3a618eecd67855b999bee01ba2b2c39a422f4876a5b66cfd2'
STARTUP_RUNS = [f'agua-loaded-startup-v{i}' for i in range(1, 13)]
STARTUP = STARTUP_RUNS[-1]
STARTUP_BASE = (ORDERED, DRAIN, 'agua-checker-reset-guards-v12', AUDIT_LINKED)
STARTUP_PARENTS = {
    STARTUP_RUNS[0]: STARTUP_BASE,
    STARTUP_RUNS[1]: (STARTUP_RUNS[0], *STARTUP_BASE),
    STARTUP_RUNS[2]: (STARTUP_RUNS[1], STARTUP_RUNS[0], ORDERED, 'agua-checker-reset-guards-v12', AUDIT_LINKED),
    STARTUP_RUNS[3]: (STARTUP_RUNS[2], STARTUP_RUNS[1], ORDERED, 'agua-checker-reset-guards-v12', AUDIT_LINKED),
    # v5 stopped without a successful new compile. v6 used the same parents.
    **{name: (STARTUP_RUNS[3], STARTUP_RUNS[2], ORDERED, 'agua-checker-reset-guards-v12')
       for name in STARTUP_RUNS[4:6]},
    STARTUP_RUNS[6]: (STARTUP_RUNS[5], STARTUP_RUNS[3], STARTUP_RUNS[2], ORDERED, 'agua-checker-reset-guards-v12'),
    **{name: (previous,) for name, previous in zip(STARTUP_RUNS[7:], STARTUP_RUNS[6:-1])},
}
STARTUP_CATALOG = '5d875ef5392dc2f6b24f310404a13c0cb322daef9c8b351b853a64f8429d1d3d'
RETRY_COQDEP = {
    LINKED: LINKED_INDEX,
    DRAIN: 'f1c5f4f30ff99cb817c62d6be051b0b3f827715ad5c6360be3c7fb6ba672b758',
    'agua-elf-service-ret-v1': '7999369e8d379496df93aa6b0452c74630c565f35fae44d3e88b626adaa95131',
    'agua-elf-return-trace-v1': 'ada51435f503b50fca4494830e5d59e6b0da48d698dbc7966da9fd7871568f4b',
    RETRIES[0]: 'd8a2801bb5eb9deb34808b52434d1706c5a931ae9c68edeb96e3dc3e036fd00f',
    RETRIES[1]: '4834ed8258ef5757813e987b6b83a0df55178969bce292414af84e1bb36fa130',
    SOURCES[0]: '128e603101c065f32cb5d8950d17b619fd16b59235a320c555e060f84efd491c',
    SOURCES[1]: 'bbbca722cbe7910767d6b22e33524ebb7017e726414bdc4f318a4c6dc8e3c8d6',
    SOURCES[2]: 'd63c540a1c57591d688ff8f19ee4a1a7f816d79f1cbe381c078001be78b50ac9',
    SOURCES[3]: '5724be8becbc40e816f7882abdd4f581b0f6a1054a7de725f9a6a8c42245c62a',
    SOURCES[4]: '35272dd28318db1bc9ae36a658e822830d7a34ff54c37b0ff3aeb7d02c40094e',
    SOURCES[5]: 'a339d9562cabad221944d316a73b51720db6d473ac863da8f6937beec1f8aaf6',
    SOURCES[6]: '4d596f1b566788f061f3ba9100b01b3044dc2aa1962ef980a49cc8969391b217',
    SOURCES[7]: '2775415ced07995e20d6a191acd7fcd0a0443843e38b269f8a466e3a13b80355',
    SOURCES[8]: '8f6cb82729a9fafef00d2443f39cea70e98b26ff7c392eb9f6d692400c52fa53',
    SOURCES[9]: 'dad7d8c30c06d675695872a7e27bf283a2d5d26fdf75d8556cf0576e0240b626',
    SOURCES[10]: 'a142dd9219c6d8c4db180fa3035b63b855827175c927369f3ad095ec87dd8f77',
    SOURCES[11]: '0602df3f2614e6bcf66274b83d147ea357f28a7490717a9154ca5b285d7edbbf',
    MAIN_RETURN[0]: '2f805d3e7787fbd8d9ae37cb694f0855f915fafbc0683c576cd624848625e549',
    MAIN_RETURN[1]: '7a75cbb6a09261fed766b1affc9e497d67e3bab3d1c4e5306b0db3e6b5f7ba7e',
    MAIN_RETURN[2]: 'a9ec665438bc94c7e64dbc22115b4580e48eb59785a88a17c55c1c622a5c177e',
    MAIN_RETURN[3]: '60340c8a7009017470cb998990a6038831856f93313ff84a96385dd411a65d76',
    MAIN_RETURN[4]: '36e33b3dc9500a47d1b41b0cbccc15c0f32138920e670b0190dd2dcd958fada8',
    OUTPUT_LOCAL[0]: 'c3f18dd8da4bbd18cf4b3e81cab04877a71af9c11aef277f16b5b2c36e58d7fd',
    OUTPUT_LOCAL[1]: '6b8de6685f55dd7ddf969d8499fbebda9c5294e6f926c8a9fc78ac548f378651',
    OUTPUT_LOCAL[2]: '13f57c42ca76a276e31e45674316d6ecd9a13a791041a19f91648223f9d99ff2',
    OUTPUT_LOCAL[3]: 'e89797c8e35a1c965a5a3dd0231d708321240ab6ffe2c1a40af150953128a0a5',
    OUTPUT_LOCAL[4]: 'ffb0a315440dc57e1105172537d4a42f4907012e0e2abdfbe1f01a7eedaefe20',
    WORKERS[0]: '5ad024a7f864639016fd4c5e1e10a3545b58ef430624ec89a9efd098ea0205a6',
}
COQDEP_SHA = '61b2728c2c1686b6be1b7fc15ac564f5a4d26d1ed43d95c03273df6419d04ed4'
AGUA = ([f'agua-checker-reset-guards-v{i}' for i in range(2, 13)] +
        """fresh694-linux-v1 agua-name-slice-v2 agua-name-slice-v3 agua-checker-strings-slices-v1
        x64-driver-mode-v1 x64-driver-mode-v2 x64-driver-abi-v1 x64-setup-guard-v1
        x64-checker-stores-v2 x64-checker-entry-v1 x64-prologue-v2 x64-prologue-v3
        x64-prologue-v4 x64-mode-entry-v1 checker-loaded-capacity-v1 checker-loaded-capacity-v2
        x64-cap-body-v1 x64-pin-loop-v1 x64-intern-entry-v1 x64-anonymous-v1 x64-checked-layout-v1
        x64-linked-checker-v1""".split())


def check(test, message):
    if not test:
        raise ValueError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def standard(group):
    files = [name + '/build.tar.gz' for name in (MAIN if group == 'main' else AGUA)]
    if group == 'main':
        files += [MAIN[i-1] + '/new-compiler-outputs.tar.gz' for i in (1, 3, 4, 5, 6, 8, 9)]
    yield from catalog(files, CATALOG[group])


def continuation_main():
    files = [name + '/build.tar.gz' for name in MORE_MAIN]
    files += [name + '/new-compiler-outputs.tar.gz' for name in MORE_MAIN[::2]]
    yield from catalog(files, MORE_CATALOG)
    yield from diagnostics(WORKERS, WORKER_CATALOG)
    yield from diagnostics([DRAIN], DRAIN_CATALOG)


def continuation_agua():
    files = [name + '/build.tar.gz' for name in RETRIES]
    files.append(RETRIES[-1] + '/new-compiler-outputs.tar.gz')
    yield from catalog(files, RETRY_CATALOG)
    yield from diagnostics(SOURCES, SOURCE_CATALOG)
    # Local retry 3 produced no new .vo files, but its markers are required by retry 4.
    files = [name + '/build.tar.gz' for name in RETURNS]
    files.extend(name + '/new-compiler-outputs.tar.gz' for name in RETURNS if name != OUTPUT_LOCAL[2])
    yield from catalog(files, RETURN_CATALOG)


def diagnostics(names, fingerprint):
    files = [name + '/' + archive for name in names for archive in ('build.tar.gz', 'new-compiler-outputs.tar.gz')]
    yield from catalog(files, fingerprint)


def catalog(files, fingerprint):
    files = {k: (EV / (k + '.sha256')).read_text().split()[0] for k in sorted(files)}
    check(digest(''.join(f'{k} {v}\n' for k, v in files.items()).encode()) == fingerprint,
          'archive digest catalog mismatch')
    for key, expected in files.items():
        name = key.split('/')[0]
        if name == 'fresh694-linux-v1':
            name = 'linux-fresh694-v1'
        yield name, name, [EV / key], expected


def special(group):
    if group == 'main':
        yield ('worker-held-count-phases-linux-fresh-v1', 'build',
               [EV / 'worker-held-count-phases-failure-v1/actual-failed-build.tar.gz'],
               '4c1d9c39f2dfac7372e9bdcb9c640e0308ff4107a2270ee20ddb8340f4b7ee38')
        yield ('worker-held-count-partial269-v1', 'build',
               [EV / 'worker-held-count-partial269-kernel-pass-v1/actual-partial-kernel-build.tar.gz'],
               '9beb74e337177bb7a9fdb59d509564f42d5969a780a87c70ce3073028630c27b')
        split = EV / 'worker-count-decision-main-failure-v1/archive-parts-v1'
        yield ('worker-count-decision-main-partial-v1', 'generation',
               [split / f'part-{i:03d}.bin' for i in range(5)],
               'b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c')
    else:
        yield ('linux-push-writer-v1', 'linux-push-writer-v1', [EV / 'push-writer-v1-stopped.tar.gz'],
               'c36caa5f2b46eb200546a8842e3ae5f94e1983ebfe07fbca2445afc95c2b1c65')
        yield ('linux-push-writer-partial583-v1', 'linux-push-writer-partial583-v1',
               [EV / 'partial583-v1-actual.tar.gz'],
               'ee880001707cc58e03749aad5a7642419fbf39463985db9930f1dab74dfe6ee7')
        # This tar stores the build contents directly, without a top-level folder.
        yield ('linux-push-writer-repair-v4', None,
               [EV / 'push-writer-repair-v4-kernel-pass-v1/actual-completed-build.tar.gz'],
               '956a7c9ddb1c43213bd8c61b2f7d4ce0fbc22827bbc6fb84742fe2173a6e8d4d')


def relative(name):
    p = Path(name)
    check(not p.is_absolute() and p.parts and '..' not in p.parts and str(p) == name, name)
    return p


def unpack(stage, name, member_root, paths, expected, members=None):
    # Read the same immutable bytes we hash. Never use tar paths for a build name.
    data = b''.join(p.read_bytes() for p in paths)
    check(digest(data) == expected, paths)
    folder = stage / name
    folder.mkdir(exist_ok=True)
    count = 0
    with tarfile.open(fileobj=io.BytesIO(data), mode='r|gz') as tar:
        for m in tar:
            if m.isdir() and m.name in ('.', './'):
                continue
            path = relative(m.name.removeprefix('./'))
            if members is not None:
                check(m.isfile() and path.parts[0] == member_root, m.name)
                members.append(path.relative_to(member_root))
            if m.isdir() or (member_root and path.parts[0] != member_root):
                continue
            tail = path.parts[1:] if member_root else path.parts
            check(m.isfile() and tail, m.name)
            out = folder.joinpath(*tail)
            if out.suffix in ('.glob', '.aux', '.cache', '.vos', '.vok'):
                continue
            out.parent.mkdir(exist_ok=True, parents=True)
            with out.open('xb') as dst, tar.extractfile(m) as src:
                shutil.copyfileobj(src, dst)
            count += 1
    check(count, 'no matching regular archive members: ' + str(paths))
    print('verified', name, expected, count, flush=True)


def driver_order(folder, *, expected=None):
    # The pinned coqdep index binds both the actual order and its -sort receipt.
    # The plan order is an input to -sort and differs from its output.
    raw = (folder / 'coqdep.json').read_bytes()
    build = folder.name
    pinned = COQDEP_SHA if build == DRIVER else RETRY_COQDEP.get(build)
    if pinned is not None:
        check(expected is None or expected == pinned, 'conflicting coqdep index')
        expected = pinned
    check(digest(raw) == expected, 'different coqdep index')
    dep = json.loads(raw)

    def local(path):
        return folder / relative(str(Path(path).relative_to(BASE / build)))

    receipt = local(dep['receipt'])
    raw = receipt.read_bytes()
    check(digest(raw) == dep['receipt_sha256'], receipt)
    run = json.loads(raw)
    check(run['cwd'] == str(BASE / build) and run['command'][1:5] == ['-sort', '-R', '.', 'ConLeche']
          and run['status'] == 'command_passed_not_proof_accepted' and run['exit_code'] == 0, receipt)
    for path, expected in run['inputs'].items():
        check(sha(local(path)) == expected, path)
    log = (receipt.parent / 'command.log').read_bytes()
    order = dep['order']
    check(digest(log) == run['evidence_files']['command.log']
          and log.decode().split() == [m + '.v' for m in order], 'coqdep log differs')
    plan = run['inputs'][str(BASE / build / 'source-plan.json')]
    modules = json.loads((folder / 'source-plan.json').read_bytes())['modules']
    check(len(order) == len(modules) and set(order) == set(modules), 'invalid coqdep permutation')
    seen = set()
    for name in order:
        check(set(modules[name]['imports']) <= seen, 'invalid dependency order: ' + name)
        seen.add(name)
    return order, plan


def driver_marker(folder, name):
    marker = json.loads((folder / 'compiled' / (name + '.json')).read_bytes())
    own = 'receipt' in marker
    ref = marker if own else marker['original_compile_receipt']
    check(marker['module'] == name and marker['proof_acceptance'] is False
          and marker['full_port_complete'] is False
          and own != ('original_compile_receipt' in marker)
          and own == Path(ref['receipt']).is_relative_to(BASE / folder.name)
          and marker['kind'] == ('compiled' if own else 'reused_successful_linux_compile'),
          'invalid marker: ' + name)
    return marker


def restore_batches(stage, build=DRIVER, *, index_sha=None):
    check(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*', build), 'invalid build name')
    directory = EV / build
    manifests = sorted(directory.glob('compiled-*.json'))
    archives = {}
    for manifest in manifests:
        whole = manifest.with_suffix('.tar.gz')
        parts = sorted(directory.glob(whole.name + '.part-*'))
        if parts:
            check(len(parts) >= 2 and parts == [directory / f'{whole.name}.part-{i:03d}'
                                                for i in range(len(parts))],
                  'missing or misnumbered compiler batch parts')
            check(not whole.exists(), 'ambiguous compiler batch')
            archives[manifest] = parts
        else:
            archives[manifest] = [whole]
    supplied = set(directory.glob('compiled-*.tar.gz')) | set(directory.glob('compiled-*.tar.gz.part-*'))
    check(manifests and supplied == {p for group in archives.values() for p in group},
          'unpaired or absent compiler batches')
    end = 0
    folder = stage / build
    for path in manifests:
        data = json.loads(path.read_bytes())
        start, end_expected = end + 1, data['end']
        check(all(type(data[k]) is int for k in ('start', 'end', 'new_compiles', 'reused', 'files'))
              and data['start'] == start <= end_expected and data['build'] == str(BASE / build)
              and path.stem == f'compiled-{start:04d}-{end_expected:04d}'
              and data['file'] == path.stem + '.tar.gz'
              and all(data[k] is False for k in ('recursive_kernel_checked', 'proof_acceptance', 'full_port_complete')),
              'invalid or discontinuous compiler batch: ' + path.name)
        members = []
        unpack(stage, build, build, archives[path], data['sha256'], members)
        if start == 1:
            order, plan = driver_order(folder, expected=index_sha)
        end = end_expected
        check(end <= len(order) and data['last'] == order[end-1] and data['plan_sha256'] == plan
              and data['files'] == len(members), 'compiler batch metadata differs: ' + path.name)
        batch = order[start-1:end]
        check({p for p in members if p.parts[0] == 'compiled'} == {Path('compiled', n + '.json') for n in batch}
              and {p for p in members if p.suffix == '.vo'} == {Path(n + '.vo') for n in batch},
              'wrong compiler markers or objects: ' + path.name)
        compiled = sum('receipt' in driver_marker(folder, name) for name in batch)
        check(data['new_compiles'] == compiled and data['reused'] == len(batch) - compiled,
              'wrong compiler batch counts: ' + path.name)
    print(build, end, 'of', len(order), 'in authenticated coqdep order', flush=True)
    return order[:end]


def check_copy(stage, previous, module, marker):
    path = Path(previous, 'compiled', module + '.json')
    raw = (stage / path).read_bytes()
    old = json.loads(raw)
    ref = old.get('original_compile_receipt', old)
    if previous == 'linux-push-writer-repair-v4':
        # Legacy markers include extra dependency metadata. Two pending inputs
        # refer through a partial copy record to the original Linux compiler.
        old['dependencies'] = {k: {'object_sha256': v['object_sha256']} for k, v in old['dependencies'].items()}
        if old['kind'] == 'reused_partial_certificate':
            copy_path = Path(previous, 'copies', module + '.json')
            copy_raw = (stage / copy_path).read_bytes()
            copy = json.loads(copy_raw)
            source = Path('linux-push-writer-v1', 'compiled', module + '.json')
            source_raw = (stage / source).read_bytes()
            ref = json.loads(source_raw)
            check(old['copy_receipt'] == str(BASE / copy_path) and old['copy_receipt_sha256'] == digest(copy_raw)
                  and copy['destination'] == str(BASE / previous / (module + '.vo'))
                  and copy['destination_sha256'] == ref['object_sha256'] == old['object_sha256']
                  and copy['module_source_sha256'] == ref['source_sha256'] == old['source_sha256']
                  and copy['original_compile_marker'] == {'path': str(BASE / source), 'sha256': digest(source_raw)}
                  and copy['original_compile_receipt'] == {k: ref[k] for k in ('receipt', 'receipt_sha256')},
                  'different partial copy: ' + module)
    check(marker['origin_marker'] == {'path': str(BASE / path), 'sha256': digest(raw)}
          and marker['original_compile_receipt'] == {k: ref[k] for k in ('receipt', 'receipt_sha256')}
          and all(marker[k] == old[k] for k in ('source_sha256', 'object_sha256', 'dependencies')),
          'different reused marker: ' + module)


def retry_prefix(stage, name, previous, reused):
    # v5 copied the verified v4 prefix. v6 copied v5 and compiled the suffix.
    # Check both immediate marker links, not just the original compiler receipt.
    folder = stage / name
    order, _ = driver_order(folder)
    markers = set((folder / 'compiled').iterdir())
    prefix = order[:len(markers)]
    check(prefix[:len(reused)] == reused
          and markers == {folder / 'compiled' / (m + '.json') for m in prefix},
          'invalid compiler prefix: ' + name)
    new = prefix[len(reused):]
    check((name == RETRIES[-1] or not new)
          and set(folder.rglob('*.vo')) == {folder / (m + '.vo') for m in new},
          'wrong new compiler outputs: ' + name)
    for i, module in enumerate(prefix):
        marker = driver_marker(folder, module)
        check(('receipt' in marker) == (i >= len(reused)), 'wrong compiler origin: ' + module)
        if i < len(reused):
            check_copy(stage, previous, module, marker)
    print(name, len(prefix), 'of', len(order), 'in authenticated coqdep order,', len(new), 'new', flush=True)
    return prefix


def timed_stop(folder, path, result, run):
    """Admit only the three recorded interruptions of timed diagnostics."""
    original = BASE / folder.name
    attempt = folder / path.parent
    evidence = EV / folder.name / 'timed-stop.json'
    check(sha(evidence) == TIMED_STOPS[folder.name], 'changed operator stop')
    tool = json.loads(evidence.read_bytes())['result']
    check(tool['exit_code'] == 0 and result.get('failure') == 'unexpected compiler failure'
          and run['status'] == 'command_failed' and run['exit_code'] == -15
          and run['failure'] == 'RuntimeError: nonzero command exit'
          and run['command'][1:-1] == ['-q', '-time', '-R', '.', 'ConLeche'],
          'wrong timed stop result')
    stop = json.loads(tool['output'])
    leader = run['leader']
    check(stop['signal'] == 'SIGTERM' and stop['action'] == 'operator stop in timed diagnostic'
          and not stop['proof_acceptance'] and not stop['full_port_complete']
          and stop['request'] == str(original / path.with_name('request.json'))
          and 0 < stop['elapsed'] <= run['elapsed_seconds']
          and stop['pid'] == leader['pid'] == leader['pgrp']
          and all(stop['identity'][key] == leader[key] for key in ('pid', 'pgrp', 'ppid', 'start_ticks')),
          'wrong timed stop worker')
    for name in ('request.json', 'command.log'):
        check(sha(attempt / name) == run['evidence_files'][name], 'changed timed stop ' + name)
    request = json.loads((attempt / 'request.json').read_bytes())
    check(all(request[key] == run[key] for key in ('command', 'cwd', 'inputs', 'expected_outputs'))
          and stop['log_sha256'] == run['evidence_files']['command.log']
          and (attempt / 'command.log').read_bytes().splitlines()[-1] == stop['last'].encode(),
          'wrong timed stop evidence')


def stopped_prefix(folder, order, result, processed):
    """Require a recorded stop at the first unprocessed coqdep entry."""
    original = BASE / folder.name
    index = len(processed)
    check(index < len(order) and processed == set(order[:index]), 'wrong source partition: ' + folder.name)
    module = order[index]
    check(result.get('status') == 'failed' and result.get('compile_only') is True
          and result.get('commands'), 'missing stop record')
    ref = result['commands'][-1]
    path = relative(str(Path(ref['receipt']).relative_to(original)))
    check(len(path.parts) == 3 and path.parts[0] == 'evidence' and path.name == 'receipt.json',
          'invalid stop receipt path')
    raw = (folder / path).read_bytes()
    check(digest(raw) == ref['receipt_sha256'], 'changed stop receipt')
    run = json.loads(raw)
    if folder.name in TIMED_STOPS:
        timed_stop(folder, path, result, run)
    elif folder.name == DRAIN:
        check(module == 'SourceParallelWorkerRegisteredHistory'
              and run['status'] == 'resource_stopped' and run['exit_code'] == -15
              and run['failure'] == 'RuntimeError: process-group RSS cap'
              and run['sampled_peak_group_rss_bytes'] > run['policy']['rss_cap_bytes'] == 12 * 1024**3
              and run['policy']['timeout_seconds'] == 300, 'wrong worker memory stop')
    else:
        check(run['status'] == 'resource_stopped' and run['failure'] == 'RuntimeError: wall time cap',
              'wrong compiler stop')
    check(run['cwd'] == str(original) and run['command'][-1] == module + '.v'
          and Path(run['command'][0]).name == 'coqc'
          and run['expected_outputs'] == [str(original / (module + '.vo'))]
          and not run.get('outputs') and not run['proof_acceptance'] and not run['full_port_complete'],
          'wrong compiler stop')
    print(folder.name, 'stopped before completing', module, flush=True)
    return index


def source_successes(stage, name):
    # New compiles are interspersed with copies, failures and blocked modules.
    # A --keep-going build is not necessarily a contiguous prefix.
    folder = stage / name
    order, _ = driver_order(folder)
    result = json.loads((folder / 'result.json').read_bytes())
    origins = json.loads((folder / 'identity.json').read_bytes())['origins']
    parents = set()
    for origin in origins:
        path = Path(origin['path'])
        check(path.parent == BASE and path.name != '..' and sha(stage / path.name / 'identity.json') == origin['identity_sha256'],
              'wrong source origin: ' + str(path))
        parents.add(path.name)
    new, reused = result['compiled_modules'], result['reused_modules']
    selected = set(new) | set(reused)
    modules = [m for m in order if m in selected]
    if name == DRAIN:
        check(result.get('failed_modules') == result.get('blocked_modules') == {},
              'wrong worker stop partition')
        stopped_prefix(folder, order, result, selected)
    elif 'failed_modules' in result:
        failed, blocked = set(result['failed_modules']), set(result['blocked_modules'])
        processed = selected | failed | blocked
        end = len(order) if processed == set(order) else stopped_prefix(folder, order, result, processed)
        check(len(selected) + len(failed) + len(blocked) == end,
              'wrong source partition: ' + name)
    check(len(modules) == len(new) + len(reused)
          and set((folder / 'compiled').iterdir()) == {folder / 'compiled' / (m + '.json') for m in modules},
          'wrong successful marker set: ' + name)
    check(set(folder.rglob('*.vo')) == {folder / (m + '.vo') for m in new},
          'wrong new compiler outputs: ' + name)
    for module in modules:
        marker = driver_marker(folder, module)
        check(('receipt' in marker) == (module in new), 'wrong compiler origin: ' + module)
        if 'receipt' not in marker:
            previous = Path(marker['origin_marker']['path']).parents[1].name
            check(previous in parents, 'unlisted marker origin: ' + module)
            check_copy(stage, previous, module, marker)
    print(name, len(modules), 'of', len(order), 'in authenticated coqdep order,', len(new), 'new', flush=True)
    return modules


def delta_plan(folder, base):
    # The archive contains the launch bytes. Validate the small, committed
    # delta against those bytes instead of requiring a generated inputs/ tree.
    from rocq_plan_delta import unpack as unpack_delta
    change = json.loads((EV / folder.name / 'delta.json').read_bytes())
    plan, pins = unpack_delta(base, change)
    check(plan == (folder / 'source-plan.json').read_bytes() and
          pins == (folder / 'source-pins.json').read_bytes(), 'delta plan or pins differ: ' + folder.name)


def compile_id(folder, module):
    marker = driver_marker(folder, module)
    ref = marker.get('original_compile_receipt', marker)
    return (marker['source_sha256'], marker['object_sha256'], marker['dependencies'],
            ref['receipt'], ref['receipt_sha256'])


def worker_origins(stage):
    """Expose two complementary partial builds, without copying four full ancestors."""
    delta_plan(stage / DRAIN, (EV / 'main-stop-selected-v2/plan.json').read_bytes())
    prefixes = {name: source_successes(stage, name) for name in [*WORKERS, DRAIN]}
    race = set(prefixes[WORKERS[0]])
    drain = set(prefixes[DRAIN])
    check((len(race), len(drain), len(race | drain)) == (1747, 1754, 1762),
          'wrong worker coverage')
    # The older selections remain available for original compiler receipts.
    # Require every older success to be represented by the same compile.
    known = {m: compile_id(stage / WORKERS[0], m) for m in race}
    for name in [*TARGETS['main'], *MORE_MAIN]:
        modules = json.loads((stage / name / 'source-plan.json').read_bytes())['modules']
        check(modules and modules.keys() <= race, 'missing worker ancestor: ' + name)
        for module in modules:
            check(compile_id(stage / name, module) == known[module], 'different worker ancestor: ' + module)
    return prefixes


def return_origin(stage):
    """Check every contributing retry, but expose only the complete return origin."""
    base = (EV / 'agua-elf-print-request-v1/plan.json').read_bytes()
    for name in RETURNS:
        delta_plan(stage / name, base)
        modules = source_successes(stage, name)
    final = RETURNS[-1]
    result = json.loads((stage / final / 'result.json').read_bytes())
    check(len(modules) == 2062 and result['status'] == 'compiled_diagnostic_not_kernel_checked'
          and not result['failed_modules'] and not result['blocked_modules']
          and not result['recursive_kernel_checked'] and not result['proof_acceptance']
          and not result['full_port_complete'], 'incomplete return origin')
    # verify_inputs follows each final marker to the original compiler. All 49
    # new objects remain in the final selection, so the intermediate builds need
    # only the dependency objects actually named by those compiler receipts.
    return final


def queue_archives():
    catalog_file = EV.parent / 'queue_origin_archives.json'
    raw = catalog_file.read_bytes()
    check(digest(raw) == QUEUE_PINS, 'different queue archive catalog')
    return json.loads(raw)


def compact_archives(builds, fingerprint, label, *, copy_only=()):
    """Bind both parts of every compact retry independently of older catalogs."""
    files = {}
    for name in builds:
        directory = EV / name
        meta = json.loads((directory / 'archive.json').read_bytes())
        files[name + '/build.retry.xz'] = meta['archive_sha256']
        output = 'new-compiler-outputs.tar.gz'
        if name in copy_only:
            check(meta['new'] == 0 and not os.path.lexists(directory / output)
                  and not os.path.lexists(directory / (output + '.sha256')), 'unexpected compiler archive: ' + name)
            continue
        files[name + '/' + output] = (directory / (output + '.sha256')).read_text().split()[0]
    check(digest(''.join(f'{k} {files[k]}\n' for k in sorted(files)).encode()) == fingerprint,
          'different ' + label + ' archive catalog')
    return files


def audit_archives():
    return compact_archives(AUDIT_PARENTS, AUDIT_CATALOG, 'audit')


def ordered_archives():
    return compact_archives(ORDERED_PARENTS, ORDERED_CATALOG, 'ordered')


def startup_archives():
    return compact_archives(STARTUP_PARENTS, STARTUP_CATALOG, 'startup', copy_only=(STARTUP_RUNS[4],))


def audit_compiles(stage, name, parents):
    # retry.unpack already checks the diagnostic partition, command order,
    # dependency pins and local receipts. Bind the external objects and copies.
    folder = stage / name
    identity = json.loads((folder / 'identity.json').read_bytes())
    check(identity['origins'] == [{'path': str(BASE / p), 'identity_sha256': sha(stage / p / 'identity.json')}
                                  for p in parents], 'different compiler origins: ' + name)
    result = json.loads((folder / 'result.json').read_bytes())
    new = set(result['compiled_modules'])
    check(set(folder.rglob('*.vo')) == {folder / (n + '.vo') for n in new},
          'different new compiler outputs: ' + name)
    for module in new:
        marker = driver_marker(folder, module)
        check('receipt' in marker and marker['object_sha256'] == sha(folder / (module + '.vo')),
              'changed new object: ' + module)
    for module in result['reused_modules']:
        marker = driver_marker(folder, module)
        previous = Path(marker['origin_marker']['path']).parents[1].name
        check(previous in parents, 'unexpected compiler parent: ' + module)
        check_copy(stage, previous, module, marker)
    if name in AUDIT_ORIGINS or name in (ORDERED, STARTUP):
        label = {ORDERED: 'ordered', STARTUP: 'startup'}.get(name, 'audit')
        check(result['status'] == 'compiled_diagnostic_not_kernel_checked'
              and not result['failed_modules'] and not result['blocked_modules']
              and result['compile_only'] is True and result['recursive_kernel_checked'] is False
              and result['proof_acceptance'] is False and result['full_port_complete'] is False,
              'incomplete ' + label + ' compiler origin: ' + name)
    return result


def audit_selection(plans, selected):
    entries, targets = {}, []
    for plan in plans:
        rows = plan['modules']
        check(all(entries[n] == rows[n] for n in entries.keys() & rows.keys()),
              'different shared audit entries')
        entries.update(rows)
        targets.extend(n for n in plan['targets'] if n not in targets)
    check(entries == selected['modules'] and targets == selected['targets'],
          'different audit selection')


def audit_inputs(stage):
    """Recover only the compiler origins for the combined recursive selection."""
    from rocq_plan_delta import unpack as unpack_delta
    rows = (EV / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    request = (EV / 'agua-elf-print-request-v1/plan.json').read_bytes()
    for name, parents in AUDIT_PARENTS.items():
        delta_plan(stage / name, rows if name == AUDIT_LINKED else request)
        audit_compiles(stage, name, parents)
    raw = (EV / 'agua-linked-audit-v1/delta.json').read_bytes()
    check(digest(raw) == AUDIT_DELTA, 'different audit plan delta')
    plan, _ = unpack_delta(rows, json.loads(raw))
    audit_selection([json.loads((stage / name / 'source-plan.json').read_bytes()) for name in AUDIT_ORIGINS],
                    json.loads(plan))
    print('Verified the 5,535-module compiler selection. No kernel result.', flush=True)


def ordered_inputs(stage):
    """Check each partial compiler run, then expose one complete selection."""
    from rocq_plan_delta import unpack as unpack_delta
    rows = (EV / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    contributed, selected = {}, set()
    for name, parents in ORDERED_PARENTS.items():
        delta_plan(stage / name, rows)
        result = audit_compiles(stage, name, parents)
        if name == ORDERED:
            selected = set(result['compiled_modules']) | set(result['reused_modules'])
        for module in result['compiled_modules']:
            check(module not in contributed, 'duplicate ordered compile: ' + module)
            contributed[module] = compile_id(stage / name, module)
    # retry.unpack checks the full module partition, including stops, failures
    # and blocked modules. Every new successful compile is used in v3. Only
    # restore the intermediate .vo copies needed by actual compiler receipts.
    check(len(selected) == 5982 and len(contributed) == 146 and contributed.keys() <= selected,
          'different ordered compiler coverage')
    for module, original in contributed.items():
        check(compile_id(stage / ORDERED, module) == original,
              'different ordered compiler receipt: ' + module)
    # The 57-target audit adds 20 linked modules that the nine worker
    # targets alone do not reach. Check the union and exact target order.
    raw = (EV / 'agua-ordered-audit-v1/delta.json').read_bytes()
    check(digest(raw) == ORDERED_DELTA, 'different ordered plan delta')
    plan, _ = unpack_delta(rows, json.loads(raw))
    plans = [json.loads((stage / name / 'source-plan.json').read_bytes())
             for name in (ORDERED, *AUDIT_ORIGINS)]
    combined = json.loads(plan)
    audit_selection(plans, combined)
    check(selected == plans[0]['modules'].keys() and len(combined['modules']) == 6002
          and len(combined['targets']) == 57
          and selected | plans[1]['modules'].keys() == combined['modules'].keys(),
          'incomplete ordered audit pair')
    print('Verified 146 new compiles in 5,982 modules and the 6,002-module union. No kernel result.', flush=True)


def startup_inputs(stage):
    """Bind each startup retry to its parents, exposing only the completed v12."""
    rows = (EV / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    contributed = {}
    replaced = False
    for name, parents in STARTUP_PARENTS.items():
        delta_plan(stage / name, rows)
        result = audit_compiles(stage, name, parents)
        for module in result['compiled_modules']:
            current = compile_id(stage / name, module)
            if module in contributed:
                # v3 replaced precisely one v2 proof. Do not silently accept
                # a second compile of any other module or an older final copy.
                old = contributed[module]
                check(not replaced and name == STARTUP_RUNS[2] and module == 'AguaLPendingPersistentLevel'
                      and Path(old[3]).is_relative_to(BASE / STARTUP_RUNS[1]) and old[0] != current[0],
                      'unexpected duplicate startup compile: ' + module)
                replaced = True
            contributed[module] = current
        if name == STARTUP:
            selected = set(result['compiled_modules']) | set(result['reused_modules'])
    modules = json.loads((stage / STARTUP / 'source-plan.json').read_bytes())['modules']
    check(replaced and len(contributed) == 163 and contributed.keys() <= selected
          and selected == modules.keys() and len(selected) == 3826, 'different startup compiler coverage')
    for module, original in contributed.items():
        check(compile_id(stage / STARTUP, module) == original, 'different startup compiler receipt: ' + module)
    print('Verified 163 startup compiles in 3,826 modules. No kernel result.', flush=True)


def queue_inputs(stage, archives):
    """Read full and compact queue archives in one pass over the common base."""
    import rocq_diagnostic_archive as retry
    base_name, tree = retry.read_base(retry.read_path(
        EV / 'agua-pending-erec-suffix-v4/build.tar.gz', retry.V4))
    retry.validate(base_name, tree)
    for key, pin in archives.items():
        build, filename = key.split('/')
        if filename == 'build.retry.xz':
            info = retry.unpack(tree, retry.V4, EV / key, pin, destination=stage)
            check(info['build'] == build and info['restored'], 'wrong compact archive')
        else:
            unpack(stage, build, build, [EV / key], pin)
    result = json.loads((stage / QUEUE / 'result.json').read_bytes())
    check(result['status'] == 'compiled_diagnostic_not_kernel_checked'
          and not result['failed_modules'] and not result['blocked_modules']
          and len(result['compiled_modules']) + len(result['reused_modules']) == 3023
          and not result['recursive_kernel_checked'] and not result['proof_acceptance']
          and not result['full_port_complete'], 'incomplete queue origin')
    return linked_successes(stage, restore_batches(stage, LINKED, index_sha=LINKED_INDEX))


def linked_successes(stage, prefix):
    """Recover the exact post-failure reuses from the verified worker inputs."""
    evidence = EV / LINKED
    raw = (evidence / 'terminal.json').read_bytes()
    check(digest(raw) == '5765ca63176375a386af0bfe6c76252ee3940060857fa2433f8bd81e2d7aad6b',
          'different linked terminal manifest')
    meta = json.loads(raw)
    check(meta['through'] == len(prefix) == 5313 and meta['unbatched_markers'] == 195
          and meta['status'] == 'failed' and not meta['preservation_only'],
          'different linked prefix')
    unpack(stage, LINKED, LINKED, [evidence / 'terminal.tar.gz'], meta['sha256'])
    folder = stage / LINKED
    result = json.loads((folder / 'result.json').read_bytes())
    check(set(result['failed_modules']) == {'AguaLPendingFrontend'} and
          result['blocked_modules'] == {'AguaLELFLinkedQueue': ['AguaLPendingFrontend'],
                                        'AguaLELFQueuedRows': ['AguaLELFLinkedQueue']},
          'different linked failure')
    order = json.loads((folder / 'coqdep.json').read_bytes())['order']
    ok = set(result['compiled_modules'] + result['reused_modules'])
    check(len(ok) == 5508 and ok == {p.stem for p in (folder/'compiled').glob('*.json')}
          and ok | result['failed_modules'].keys() | result['blocked_modules'].keys() == set(order)
          and set(prefix) <= ok, 'linked marker set differs')
    for name in order[len(prefix):]:
        if name in ok:
            check_copy(stage, QUEUE, name, driver_marker(folder, name))
    # verify_inputs recovers omitted data files by exact name and hash.
    return [name for name in order if name in ok]


def x64_evidence(stage):
    # This older run retained its metadata and logs loose. Source and object
    # bytes are available in downstream builds under the original SHA256.
    evidence = EV / 'x64artifact-v1'
    manifest = evidence / 'root-review.json'
    check(sha(manifest) == '379e1de102d436de91fb221626ce80fb3cbfc1c6c01cadaba4a23db82fcf781a',
          manifest)
    for key, expected in json.loads(manifest.read_bytes())['preserved_files'].items():
        name = relative(key)
        out = stage / 'linux-x64artifact-v1' / re.sub('^commands/', 'evidence/', str(name))
        out.parent.mkdir(exist_ok=True, parents=True)
        data = (evidence / name).read_bytes()
        check(digest(data) == expected, name)
        with out.open('xb') as dst:
            dst.write(data)


def verify_inputs(stage, targets, snapshot=None, prefixes=None, *, trial=False):
    # Only .v and .vo can be missing from an archive. For an omitted file
    # use an exact-name, exact-hash data copy. Never synthesize controls.
    store, seen = {}, {}
    folders = set(stage.iterdir())
    for folder in sorted(folders):
        for f in folder.glob('*.v*'):
            if f.suffix in ('.v', '.vo') and f.is_file():
                store.setdefault((f.name, sha(f)), f)
    copies = links = linked_bytes = 0

    def require(original, expected):
        nonlocal copies, links, linked_bytes
        path = relative(str(Path(original).relative_to('/workspace')))
        absolute = Path('/workspace') / path
        if absolute.is_relative_to(BASE):
            local = stage / absolute.relative_to(BASE)
            if not local.exists() and len(local.relative_to(stage).parts) == 2:
                source = store.get((local.name, expected))
                if source and local.parent.is_dir():
                    # In a disposable trial both files live in the same private
                    # tree. Keep published builds independent. In either case
                    # require() hashes the new path before accepting it.
                    check(not source.is_symlink() and not source.parent.is_symlink()
                          and not local.parent.is_symlink(), local)
                    linked = False
                    if trial:
                        try:
                            local.hardlink_to(source)
                        except OSError as error:
                            if error.errno not in (errno.EXDEV, errno.EPERM, errno.EOPNOTSUPP,
                                                  errno.EMLINK, errno.ENOSYS):
                                raise
                        else:
                            linked = True
                            links += 1
                            linked_bytes += local.stat().st_size
                    if not linked:
                        with local.open('xb') as dst, source.open('rb') as src:
                            shutil.copyfileobj(src, dst)
                        copies += 1
        else:
            check(absolute.is_relative_to(ROOT), absolute)
            local = snapshot / absolute.relative_to(ROOT) if snapshot else absolute
        if local not in seen:
            seen[local] = sha(local)
        check(seen[local] == expected, local)
        return local

    # Many retry markers point to one original receipt. Each marker must
    # still bind its own source, output and receipt hash. Verify the immutable
    # receipt's file list just once per path, module, source and output.
    verified = set()
    for name in targets:
        folder = stage / name
        plan = json.loads((folder / 'source-plan.json').read_bytes())['modules']
        modules = (prefixes or {}).get(name, list(plan))
        for module in modules:
            row = plan[module]
            check(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', module), module)
            marker = json.loads((folder / 'compiled' / (module + '.json')).read_bytes())
            check(row['sha256'] == marker['source_sha256'], module)
            require(BASE / name / (module + '.v'), marker['source_sha256'])
            require(BASE / name / (module + '.vo'), marker['object_sha256'])
            ref = marker.get('original_compile_receipt', marker)
            path = require(ref['receipt'], ref['receipt_sha256'])
            key = (path, module, row['sha256'], marker['object_sha256'])
            if key in verified:
                continue
            receipt = json.loads(path.read_bytes())
            cwd = Path(receipt['cwd'])
            check(cwd.parent == BASE and stage / cwd.name in folders, cwd)
            source_plan = stage / cwd.name / 'source-plan.json'
            identity = stage / cwd.name / 'identity.json'
            check(identity.is_file() and source_plan.is_file(), cwd)
            check(receipt['inputs'].get(str(cwd / (module + '.v'))) == row['sha256'],
                  'compiler source differs: ' + module)
            check(receipt['outputs'] == {str(cwd / (module + '.vo')): marker['object_sha256']}, module)
            for group in ('inputs', 'outputs'):
                for path, expected in receipt[group].items():
                    require(path, expected)
            for filename, expected in receipt['evidence_files'].items():
                require(Path(ref['receipt']).parent / relative(filename), expected)
            verified.add(key)
        print(name, len(modules), 'compiler receipt inputs located', flush=True)
    print(copies, 'exact data copies,', len(seen), 'checked files')
    print(len(verified), 'distinct compiler receipts')
    if trial:
        print(links, 'private links avoided copying', linked_bytes, 'bytes')


def install_origins(stage, names, shared):
    """Compare shared receipts before moving anything. Never merge directories."""
    fresh = set()
    for name in sorted(names):
        destination = BASE / name
        if not os.path.lexists(destination):
            fresh.add(name)
            continue
        check(name in shared and not destination.is_symlink() and destination.is_dir(),
              'destination exists: ' + name)
        source = stage / name
        for item in source.rglob('*'):
            current = destination / item.relative_to(source)
            check(not current.is_symlink() and (current.is_dir() if item.is_dir() else
                  current.is_file() and sha(current) == sha(item)),
                  'conflicting shared origin: ' + str(current))
        # A later --check-origins walks the whole plan. A stray marker
        # could turn a failed or unattempted module into a reuse candidate.
        if (source / 'compiled').is_dir():
            check({p.name for p in (source / 'compiled').iterdir()} ==
                  {p.name for p in (destination / 'compiled').iterdir()},
                  'different shared marker inventory: ' + name)
        print('verified existing shared origin', name, flush=True)
    for name in sorted(fresh):
        destination = BASE / name
        destination.mkdir(mode=0o700)
        for child in (stage / name).iterdir():
            child.rename(destination / child.name)


def main():
    global EV
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group', choices=TARGETS)
    parser.add_argument('--restore', action='store_true')
    parser.add_argument('--continuation', action='store_true',
                        help='include worker or Agua driver, source and sequential return origins')
    parser.add_argument('--linked', action='store_true',
                        help='also restore the worker queue and completed linked frontend batches')
    parser.add_argument('--audit', action='store_true',
                        help='include both compiler origins for the 5,535-module Agua audit, implying --linked')
    parser.add_argument('--ordered', action='store_true',
                        help='include the 5,982-module ordered workers and main drain, implying --audit')
    parser.add_argument('--startup', action='store_true',
                        help='include the 3,826-module loaded startup origin, implying --ordered')
    parser.add_argument('--snapshot', action='store_true',
                        help='read archives and controls from a staged checkout while Git is fetching')
    args = parser.parse_args()
    if args.startup:
        if args.group != 'agua':
            parser.error('--startup requires the agua group')
        args.ordered = True
    if args.ordered:
        if args.group != 'agua':
            parser.error('--ordered requires the agua group')
        args.audit = True
    if args.audit:
        if args.group != 'agua':
            parser.error('--audit requires the agua group')
        args.linked = True
    if args.linked:
        if args.group != 'agua':
            parser.error('--linked requires the agua group')
        args.continuation = True
    snapshot = BASE / 'recovery/selection' if args.snapshot else None
    if snapshot:
        EV = snapshot / EV.relative_to(ROOT)
        print('Prechecking staged controls. --check-origins still requires original paths.')
    check(BASE.resolve(strict=True) == BASE and EV.resolve(strict=True) == EV, 'non-canonical roots')
    specs = [*standard(args.group), *special(args.group)]
    targets = TARGETS[args.group].copy()
    if args.continuation and args.group == 'main':
        specs.extend(continuation_main())
        targets = [DRAIN, *WORKERS]
    if args.continuation and args.group == 'agua':
        specs.extend(continuation_agua())
    if args.linked:
        # The reused CachedPending prerequisites have original compiler
        # inputs in each of the three historical main builds.
        specs.extend(special('main'))
        archives = queue_archives()
        if args.audit:
            # Decode the compact base once for both the queue and the later diagnostics.
            archives.update(audit_archives())
        if args.ordered:
            # special('main') is already present for the linked queue.
            specs.extend(standard('main'))
            specs.extend(continuation_main())
            archives.update(ordered_archives())
            if args.startup:
                archives.update(startup_archives())
    names = {name for name, _, _, _ in specs}
    if args.linked:
        names.update(k.split('/')[0] for k in archives)
        names.add(LINKED)
    if args.group == 'agua':
        names.add('linux-x64artifact-v1')
        if args.continuation:
            names.add(DRIVER)
            targets.extend([DRIVER, *RETRIES, *SOURCES])
    shared = {s[0] for s in special('main')} if args.linked or args.group == 'main' else set()
    if args.ordered:
        # Support an earlier main --continuation or agua --audit restore
        # without merging or overwriting any existing directories.
        shared = names - (STARTUP_PARENTS if args.startup else ORDERED_PARENTS).keys()
    if args.restore:
        for name in names - shared:
            check(not os.path.lexists(BASE / name), 'destination exists: ' + name)
    with tempfile.TemporaryDirectory(prefix='origin-staging-', dir=BASE) as tmp:
        stage = Path(tmp)
        for spec in specs:
            unpack(stage, *spec)
        if args.group == 'agua':
            x64_evidence(stage)
        prefixes = {}
        if args.ordered or (args.continuation and args.group == 'main'):
            prefixes = worker_origins(stage)
        if DRIVER in targets:
            prefixes[DRIVER] = restore_batches(stage)
            previous = DRIVER
            for name in RETRIES:
                prefixes[name] = retry_prefix(stage, name, previous, prefixes[previous])
                previous = name
            for name in SOURCES:
                prefixes[name] = source_successes(stage, name)
            targets.append(return_origin(stage))
        if args.linked:
            prefixes[LINKED] = queue_inputs(stage, archives)
            targets.extend([QUEUE, LINKED])
            if args.audit:
                audit_inputs(stage)
                if args.ordered:
                    ordered_inputs(stage)
                    targets = [ORDERED, *AUDIT_ORIGINS, DRAIN, *WORKERS, *targets]
                    if args.startup:
                        startup_inputs(stage)
                        targets.insert(0, STARTUP)
                else:
                    targets.extend(AUDIT_ORIGINS)
        check({p.name for p in stage.iterdir()} == names, 'unexpected staging directories')
        verify_inputs(stage, targets, snapshot, prefixes, trial=not args.restore)
        if args.restore:
            install_origins(stage, names, shared)
    print('Restored' if args.restore else 'Trial passed', 'without proof acceptance.')
    print('Supporting directories may be partial. Only use the following explicit origins.')
    print('Check separately with rocq_incremental.py --check-origins --prefix',
          BASE / 'opam/conleche-linux', ' '.join('--origin ' + str(BASE / n) for n in targets))


if __name__ == '__main__':
    main()
