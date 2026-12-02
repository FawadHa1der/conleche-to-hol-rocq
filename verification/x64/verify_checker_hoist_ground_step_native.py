#!/usr/bin/env python3
"""Check the exact Linux-frozen ground-step objects with the audited native kernel.

Preparation and review only inspect identities. A checker runs only with --audit.
The original Linux candidate is never mutated by this helper.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKSPACE = ROOT.parent
NATIVE = WORKSPACE / '.proof-native'
OBJECTS = NATIVE / 'x64-ground-step5093'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PREFLIGHT = ROOT / 'verification/logs/x64-ground-step-native-preflight.json'
PROPOSAL = ROOT / 'verification/logs/x64-ground-step-native-audit-proposal.json'
RECEIPT = OBJECTS / 'native-checkpoint.json'
LOG = OBJECTS / 'native-kernel.log'
CATEGORIES = ['Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:']
RSS_LIMIT = 1258291
FREE_KIB_FLOOR = 2097152
FREE_PERCENTAGE_FLOOR = 20
SAMPLE_SECONDS = 0.2
TIME_LIMIT_SECONDS = 600


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def host_memory():
    vm = subprocess.check_output(['/usr/bin/vm_stat'], text=True)
    page_size = int(re.search(r'page size of (\d+) bytes', vm).group(1))
    # Count only actually free pages, excluding inactive/speculative/compressed pages.
    free_pages = int(re.search(r'^Pages free:\s*(\d+)\.', vm, re.M).group(1))
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
    percentage = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
    return {'host_free_pages': free_pages, 'host_page_size_bytes': page_size,
            'host_actually_free_kib': free_pages * page_size // 1024,
            'host_memory_free_percentage': percentage}


def check_identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest, 'original candidate must remain unaudited'
    pairs = {**manifest['dependencies'], **manifest['targets']}
    assert len(manifest['files']) == 3664 and len(manifest['dependencies']) == 5089
    assert len(manifest['targets']) == 4 and len(pairs) == 5093
    inventory = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(inventory) == len(set(inventory)) and set(inventory) == set(pairs)
    for relative, expected in {**manifest['files'], **manifest.get('supplemental_files', {})}.items():
        assert digest(ROOT / relative) == expected, relative
    for name, pair in pairs.items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert digest(OBJECTS / (name + suffix)) == pair[key], (name, suffix)
    provenance = json.loads(PROVENANCE.read_text())
    assert (provenance['ocaml'], provenance['rocq_runtime'], provenance['rocq_core']) == ('5.4.1', '9.2.0', '9.2.0')
    assert len(provenance['native_artifact_sha256']) == 3705
    for name, expected in provenance['native_artifact_sha256'].items():
        assert digest(Path(name)) == expected, name
    committed = subprocess.check_output(['git', 'show', '73713480:verification/logs/rocq-native-toolchain-checkpoint.json'], cwd=ROOT)
    assert hashlib.sha256(committed).hexdigest() == digest(PROVENANCE), 'native provenance differs from saved main4178'
    compatibility = provenance['compatibility']
    assert digest(Path(compatibility['kernel_log'])) == compatibility['kernel_log_sha256']
    compatibility_log = Path(compatibility['kernel_log']).read_text()
    assert all(re.search(re.escape(label) + r'\s*<none>', compatibility_log) for label in CATEGORIES)
    libraries = manifest['installed_library_inventory']
    assert len(libraries) == 703
    old_prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    local_inventory = {}
    for old_path, expected in libraries.items():
        assert old_path.startswith(old_prefix), old_path
        local = NATIVE / 'linux-coqlib' / old_path[len(old_prefix):]
        assert digest(local) == expected, old_path
        local_inventory[str(local)] = expected
    assert {str(p) for p in (NATIVE / 'linux-coqlib').rglob('*.vo')} == set(local_inventory)
    return manifest, provenance


def configuration(manifest, provenance):
    prefix = Path(provenance['prefix'])
    environment = dict(provenance['runtime_environment'])
    environment.update(PATH=str(prefix / 'bin') + os.pathsep + os.environ['PATH'], OCAMLRUNPARAM='o=20')
    command = [str(prefix / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib'),
               '-R', str(OBJECTS), 'ConLeche', *manifest['recursively_rechecked_standard_roots']]
    for name in manifest['target_modules']:
        command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {
        'status': 'Prepared for independent review; no native checker launched.',
        'linux_candidate_directory': manifest['canonical_object_root'],
        'native_object_directory': str(OBJECTS),
        'unchanged_candidate_manifest_sha256': digest(OBJECTS / 'checkpoint.json'),
        'unchanged_module_inventory_sha256': digest(OBJECTS / 'modules.json'),
        'source_object_pairs': 5093, 'prior_pairs': 5089, 'new_targets': manifest['target_modules'],
        'frozen_input_count': 3664, 'byte_identical_linux_libraries': 703,
        'native_provenance': str(PROVENANCE.relative_to(ROOT)), 'native_provenance_sha256': digest(PROVENANCE),
        'native_runtime_artifacts_verified': 3705,
        'native_checker': {'path': command[0], 'sha256': digest(Path(command[0]))},
        'native_environment': environment, 'command': command,
        'platform': {'system': platform.system(), 'machine': platform.machine(),
                     'macos': platform.mac_ver()[0], 'rocq': '9.2.0', 'ocaml': '5.4.1'},
        'guards': {'rss_limit_kib': RSS_LIMIT, 'host_actually_free_kib_floor': FREE_KIB_FLOOR,
                   'host_memory_free_percentage_floor': FREE_PERCENTAGE_FLOOR,
                   'sampling_seconds': SAMPLE_SECONDS, 'additional_time_limit_seconds': TIME_LIMIT_SECONDS},
        'linux_preflight': str(PREFLIGHT.relative_to(ROOT)), 'linux_preflight_sha256': digest(PREFLIGHT),
        'native_helper': str(Path(__file__).relative_to(ROOT)), 'native_helper_sha256': digest(Path(__file__)),
        'scope': 'Same frozen source/object pairs and Linux library bytes; only the independently audited kernel platform changes. This is proof checking on the host, not the still-open compiler/ISA/native checker-artifact correspondence.'
    }


def review():
    manifest, provenance = check_identities()
    expected = configuration(manifest, provenance)
    proposal = json.loads(PROPOSAL.read_text())
    assert {k: v for k, v in proposal.items() if k != 'preparation_host_memory'} == expected
    return manifest, proposal


def audit():
    manifest, proposal = review()
    before = host_memory()
    assert before['host_memory_free_percentage'] >= FREE_PERCENTAGE_FLOOR, 'host percentage below floor before launch'
    assert before['host_actually_free_kib'] >= FREE_KIB_FLOOR, 'actually free host pages below floor before launch'
    assert before['host_actually_free_kib'] >= FREE_KIB_FLOOR + RSS_LIMIT, 'not enough free pages for cap plus floor before launch'
    assert not LOG.exists() and not RECEIPT.exists(), 'preserve an earlier native attempt before another launch'
    env = dict(os.environ, **proposal['native_environment'])
    peak, minimum_kib, minimum_percentage = 0, before['host_actually_free_kib'], before['host_memory_free_percentage']
    started = time.monotonic()
    stopped = None
    with LOG.open('w', buffering=1) as out:
        print('INDEPENDENT NATIVE TARGET AUDIT OF BYTE-IDENTICAL LINUX-FROZEN OBJECTS', file=out)
        print('EXACT_COMMAND ' + json.dumps(proposal['command']), file=out)
        print('EXACT_ENVIRONMENT ' + json.dumps(proposal['native_environment'], sort_keys=True), file=out)
        print('GUARDS ' + json.dumps(proposal['guards'], sort_keys=True), file=out)
        process = subprocess.Popen(proposal['command'], cwd=OBJECTS, env=env, stdout=out, stderr=out)
        while process.poll() is None:
            sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(process.pid)], capture_output=True, text=True)
            if sample.returncode == 0 and sample.stdout.strip():
                peak = max(peak, int(sample.stdout.strip()))
            memory = host_memory()
            minimum_kib = min(minimum_kib, memory['host_actually_free_kib'])
            minimum_percentage = min(minimum_percentage, memory['host_memory_free_percentage'])
            elapsed = time.monotonic() - started
            if peak > RSS_LIMIT or minimum_kib < FREE_KIB_FLOOR or minimum_percentage < FREE_PERCENTAGE_FLOOR or elapsed > TIME_LIMIT_SECONDS:
                stopped = {'rss_kib': peak, **memory, 'elapsed_seconds': elapsed}
                print('RESOURCE LIMIT: native audit terminated, no success claimed. ' + json.dumps(stopped), file=out)
                process.terminate()
                try:
                    process.wait(timeout=13)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                break
            time.sleep(SAMPLE_SECONDS)
        exit_code = process.wait()
        seconds = round(time.monotonic() - started, 2)
        print(f'X645093_NATIVE_KERNEL_CHECKER_EXIT={exit_code}; exclusive hold may be released', flush=True)
        print(f'Exit {exit_code}; seconds {seconds}; peak RSS KiB {peak}; minimum actually free host KiB {minimum_kib}; minimum host percentage {minimum_percentage}', file=out)
    text = LOG.read_text()
    empty = all(re.search(re.escape(label) + r'\s*<none>', text) for label in CATEGORIES)
    success = exit_code == 0 and stopped is None and empty and not re.search(r'(^|\n)(?:Error:|Fatal error:)', text)
    manifest['audit'] = {'exit_code': exit_code, 'seconds': seconds, 'peak_rss_kib': peak,
                         'minimum_host_actually_free_kib': minimum_kib, 'minimum_host_memory_free_percentage': minimum_percentage,
                         'command': proposal['command'], 'kernel_log_sha256': digest(LOG),
                         'all_four_assumption_categories_empty': empty, 'resource_stop': stopped}
    manifest['audit_pending'] = not success
    manifest['audit_environment'] = proposal['native_environment']
    manifest['audit_checker'] = proposal['native_checker']
    manifest['audit_platform'] = proposal['platform']
    manifest['audit_guards'] = proposal['guards']
    manifest['native_checked_object_root'] = str(OBJECTS)
    manifest['native_audit_proposal'] = str(PROPOSAL.relative_to(ROOT))
    manifest['native_audit_proposal_sha256'] = digest(PROPOSAL)
    manifest['preserved_unaudited_linux_candidate_manifest_sha256'] = proposal['unchanged_candidate_manifest_sha256']
    supplemental = dict(manifest.get('supplemental_files', {}))
    for path in [PROVENANCE, PREFLIGHT, PROPOSAL, Path(__file__)]:
        supplemental[str(path.relative_to(ROOT))] = digest(path)
    manifest['supplemental_files'] = supplemental
    if success:
        review()  # all original inputs, objects, libraries and native runtime bytes rechecked
    RECEIPT.write_text(json.dumps(manifest, indent=2) + '\n')
    print('NATIVE5093_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--prepare-only', action='store_true')
    group.add_argument('--review-only', action='store_true')
    group.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    if args.prepare_only:
        assert not PROPOSAL.exists(), 'preserve the reviewed proposal'
        manifest, provenance = check_identities()
        proposal = configuration(manifest, provenance)
        proposal['preparation_host_memory'] = host_memory()
        PROPOSAL.write_text(json.dumps(proposal, indent=2) + '\n')
        print('PREPARED_NATIVE5093_METADATA_ONLY', json.dumps({'pairs': 5093, 'libraries': 703, 'runtime_artifacts': 3705, 'host_memory': proposal['preparation_host_memory']}))
    elif args.review_only:
        review()
        print('REVIEWED_NATIVE5093_METADATA_ONLY: exact5093 pairs/703 libraries/3705 native runtime hashes; no checker launched.')
    else:
        audit()


if __name__ == '__main__':
    main()
