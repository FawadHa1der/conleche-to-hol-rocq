#!/usr/bin/env python3
"""Serial firstchecks for three exact string-byte/RSlice bridges over accepted5677.
Only --compile launches a compiler; metadata verification performs no host probe.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path
ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-typed-name-string-bridge-work'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-typed-name-string-bridge-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-string-utf8-converse-checkpoint.json'
PRIOR_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
SOURCE_CHECKPOINT = ROOT / 'verification/logs/x64-typed-name-string-bridge-source-checkpoint.json'
SOURCE_REVIEW = ROOT / 'verification/logs/x64-typed-name-string-bridge-source-review.json'
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
LAST_MEMORY_SAMPLE = None
MODULES = ['AguaLArenaTypedNameStringBytes', 'AguaLArenaNameStringSlices', 'AguaLArenaNameStringSlicesAppend']
EVIDENCE_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-checkpoint.json': '78e7d71bb26ed0128fc159dfbe0f86e278f7e568eaeee2d3de9672f454cb5c60', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-review.json': 'a450557e96fe48904518769078e0bf5b290daa98587452649e76c614e13e6016', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_string_utf8_converse_native.py': '1b7ab005436057f61fb9a8926bb115c7518ac79d3aea613084830da54ef64954', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-string-utf8-converse-checkpoint.json': 'cbc03260a31c9c8c5e78a34d5c9db642699d83c1210fb924208df088f5e63d01', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-root-endpoint-review.json': 'fa00edd606c5f5e90386ad07c772bd037f9550ac696429958ca6fa552c2061b4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-plan.json': 'a762adb50e887edcfd013e3430b4068bc9222d49950c0db9d96e9c1b9e613d03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrStore.lean': '800021e6a578caac5923c409b9dec23a681d929c3f068100b49b48838cc6f6f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/ArenaRel.lean': '2e80fd046fb3b051600a2987d69fba236d203ee535f49c5d9314f929f9d28b8b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Store.lean': '50debe5495062a876310838a45951f28235ed38cfb048debb836a23506153656', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/WF.lean': '05bb9b1316f924ceb8fa78273b19d668f873bf234d983c7034be2da8fe2e265d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Denote.lean': '820e49b23cb8685c5bdd11df47ff95089fc78308820fcc8c4466c58e4f1ba2bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Monad.lean': 'f3a88164ac9102cc4d057eba639489c2ed407d9d2e96f1e2eaab592d0340f8ff', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Prelude.lean': '3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Data/String/Defs.lean': 'd7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaTypedNameStringBytes.v': '2be2db19c5c5fb6248b3da11eada329c5a44356b68b803fdfd2913ce6bd578fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaNameStringSlicesAppend.v': 'a1afff708c308c83f545603a4a388f6b165fca01a9cb997695f192783e44bf1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppend.v': 'dfc1441f659dfd84c237ed7179f3513f522d0211e574eafc3060522cc5656512', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendContracts.v': '63350d373e7c73f7837494514332160fa504947060db0f8591991edbc7496a2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendControl.v': '1366762691d18d884be5ba94710492d7b66756e8bed9422a7a484b6421d3c4f8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendFields.v': 'f1a9aa5bd390bf01300d1cfed199da488b88de51b0844bcf5bccfb50eb29668e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendOtherCount.v': 'b5cdb86e9f75fb46ebaca4c751b12e3c18f62c3c28a4efdd156e472ddfb05160', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendRecordRoom.v': 'afaa8ef3f5c1327ce51f2ba8fd3299bf728946f10819ba4eb34e785191f0f0f4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaInitialLevels.v': '8ff8182951a62f01a6627e858dc95276d4afceccf4755573aa8ab900d006fbda', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaInitialStorage.v': '63ab1f3faa787ed5ee26610cdf51195e84396901e4aa13331eeed39bacff47fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBounded.v': '42706ab06e43a9fc3a911fb91bb20963780f48220088f821ae14526a6edf0e29', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringMatch.v': 'e7aa3a9f06aa7bdbcf303066ee4ee19a7c4210025e5da3d994daaddf1a10441e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedAppend.v': '78151fc692dbb12f06b5012076740c9f1bd40566a340c00b1e9bfbb8d95a861b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedObservations.v': '3da0e896e5a10de4f5f5c92f2655a9e8c63b06756d8c668008c9018757d72d87', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedPool.v': '1230275f133d391830929fa6b84e021570fa018139e63c9d5d87c796529e581e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemaArrays.v': '94789b4eb2915da6c975f7102ebf149c358821ff2db58a6c0ca74e6b38a0ce5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSlots.v': '56f005a1814774fd9b248180ca0c3ecd5968db005b69eb1f51164c2e698906e5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameIntern.v': '837732fca463c0e8785fdfbed3a18ae0bc62ed4169ef06938bb905408ce5895d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringArenaFrame.v': 'eb22271fa5e376235dce006eb47997b53e113275c96cacafa03893bcbd1b3d3e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringWriteFrame.v': '293a19b2ff3f622e7ecd6fb65c5ed7ca0d1d197265bc7003fe5436e35b7c061c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Scan.v': 'cb8e377fdf484e7c8735df85c539880e70306b4e23076eff318644a0a2188f9c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8DecodeEncode.v': '7e1c10dd1c1ebdb6246926d91b2f06f742b19f9d2204dfaf46911ea0c485e676', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-originals/ScanUtf8DecodeEncode.v': 'f3e1a6c9059b0833ef2d445729ff0518b3b161bb660c6356067f50039d8b568e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-source-checkpoint.json': 'ab8da08a53b00accfc26a40da3b2142ac6a16dc1e4c225041b162cc67e4d0e56', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Encode.v': 'efbb7fdc42bcf68d17885c65687edabb516f2d30b73122037be3a5adc433577d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Roundtrip.v': 'bfe4dbf6152eef88b7fab02bcb0f1a2283a634631675519f49bf02438b626c2a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d'}


def sha(path):
    with path.open('rb') as stream:
        fcntl.fcntl(stream.fileno(), 48, 1)  # Darwin F_NOCACHE on this read-only descriptor.
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def memory():
    global LAST_MEMORY_SAMPLE
    vm_start = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    text = subprocess.check_output(['/usr/bin/vm_stat'], text=True)
    vm_end = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    size = int(re.search(r'page size of (\d+) bytes', text).group(1))
    pages = int(re.search(r'^Pages free:\s*(\d+)\.', text, re.M).group(1))
    pressure_start = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
    pressure_end = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    percentage = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
    LAST_MEMORY_SAMPLE = {
        'vm_stat_command': ['/usr/bin/vm_stat'], 'vm_stat_raw': text,
        'vm_stat_started': vm_start, 'vm_stat_finished': vm_end,
        'page_size_bytes': size, 'free_pages': pages, 'host_actually_free_kib': pages * size // 1024,
        'memory_pressure_command': ['/usr/bin/memory_pressure', '-Q'], 'memory_pressure_raw': pressure,
        'memory_pressure_started': pressure_start, 'memory_pressure_finished': pressure_end,
        'host_memory_free_percentage': percentage,
        'timing_scope': 'Command start/end brackets, not atomic snapshots; vm_stat is sampled first.'}
    return pages * size // 1024, percentage

def preserve_prelaunch_observation(name, source_digest, free, percentage):
    assert LAST_MEMORY_SAMPLE is not None
    assert LAST_MEMORY_SAMPLE['host_actually_free_kib'] == free
    assert LAST_MEMORY_SAMPLE['host_memory_free_percentage'] == percentage
    started = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    command = ['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())]
    sample = subprocess.run(command, text=True, capture_output=True)
    finished = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    raw_rss = sample.stdout.strip()
    rss = int(raw_rss) if sample.returncode == 0 and raw_rss.isdigit() else None
    data = {'scope': 'Observation before unchanged prelaunch assertions. No compiler has been launched.',
            'module': name, 'source_sha256': source_digest, 'helper_path': str(Path(__file__).resolve()),
            'helper_sha256': sha(Path(__file__)), 'helper_pid': os.getpid(),
            'memory_sample': LAST_MEMORY_SAMPLE, 'self_rss_command': command,
            'self_rss_started': started, 'self_rss_finished': finished,
            'self_rss_exit': sample.returncode, 'self_rss_raw_stdout': sample.stdout,
            'self_rss_raw_stderr': sample.stderr, 'self_current_rss_kib': rss,
            'self_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
            'rss_scope': 'Darwin ps current helper RSS and getrusage peak helper RSS; neither is compiler RSS.',
            'unchanged_limits': LIMITS,
            'required_prelaunch_actually_free_kib': LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'],
            'captured_free_meets_floor': free >= LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'],
            'captured_percentage_meets_floor': percentage >= LIMITS['host_memory_free_percentage']}
    directory = LOGS / 'prelaunch-observations'
    directory.mkdir(exist_ok=True)
    number = 1
    while (directory / f'{name}-sample{number:03d}.json').exists():
        number += 1
    path = directory / f'{name}-sample{number:03d}.json'
    with path.open('x') as output:
        output.write(json.dumps(data, indent=2) + '\n')
        output.flush()
        os.fsync(output.fileno())
    print('PRESERVED_PRELAUNCH_OBSERVATION', str(path), free, percentage, rss, flush=True)

def verify_evidence():
    for path, expected in EVIDENCE_PINS.items():
        assert sha(Path(path)) == expected, path
    checkpoint = json.loads(SOURCE_CHECKPOINT.read_text())
    review = json.loads(SOURCE_REVIEW.read_text())
    assert checkpoint['source_order'] == MODULES and set(checkpoint['sources']) == set(MODULES)
    assert review['immutable_originals_verified'] == 3
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in MODULES:
        entry = checkpoint['sources'][name]
        original = Path(entry['original_path'])
        assert sha(original) == entry['original_sha256'] == entry['sha256']
        assert review['sources'][name]['source']['sha256'] == entry['sha256']
        assert Path(review['sources'][name]['immutable_original']['path']) == original
        assert clean(original.read_text()) == clean((ROOT/'rocq'/(name+'.v')).read_text())
    return checkpoint


def verify():
    checkpoint = verify_evidence()
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert sha(Path(prior['audit']['kernel_log'])) == prior['audit']['kernel_log_sha256']
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5677 and len(prior['canonical_object_stores']) == 26
    assert prior['native_checked_object_roots'] == list(map(str, PRIOR_ROOTS))
    assert prior['imported_module_count'] == 13 and prior['newly_compiled_module_count'] == 1
    seen = set()
    for store, directory in zip(prior['canonical_object_stores'], PRIOR_ROOTS):
        assert store['directory'] == str(directory) and directory.parent == NATIVE
        assert not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        for name,pair in store['pairs'].items():
            assert pair == pairs[name]
            for suffix,key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert sha(directory/(name+suffix)) == pair[key], (name,suffix)
    assert seen == set(pairs) and not set(MODULES).intersection(pairs)
    available = set(pairs)
    for name in MODULES:
        assert set(checkpoint['sources'][name]['direct_imports']) <= available
        available.add(name)
    assert len(available) == 5680
    for name,expected in {**prior['files'],**prior['supplemental_files']}.items():
        assert sha(ROOT/name) == expected, name
    assert BUILD.is_dir() and {p.stem for p in BUILD.glob('*.vo')} <= set(MODULES)
    provenance = json.loads(PROVENANCE.read_text())
    assert len(provenance['native_artifact_sha256']) == 3705
    for name,expected in provenance['native_artifact_sha256'].items():
        assert sha(Path(name)) == expected, name
    prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(prior['installed_library_inventory']) == 703
    expected_libraries = set()
    for path,expected in prior['installed_library_inventory'].items():
        assert path.startswith(prefix)
        local = NATIVE/'linux-coqlib'/path[len(prefix):]
        assert sha(local) == expected,path
        expected_libraries.add(local)
    assert set((NATIVE/'linux-coqlib').rglob('*.vo')) == expected_libraries
    compiler,environment = configuration(provenance)
    assert str(compiler) == prior['compilation']['compiler']
    assert sha(compiler) == prior['compilation']['compiler_sha256']
    assert environment == prior['compilation']['environment']
    return prior,provenance


def configuration(provenance):
    proposal = json.loads((ROOT / 'verification/logs/x64-ground-step-native-audit-proposal.json').read_text())
    compiler = Path(provenance['prefix']) / 'bin/coqc'
    assert provenance['native_artifact_sha256'][str(compiler)] == sha(compiler)
    return compiler, dict(proposal['native_environment'])

def source(name):
    return (GENERATED if name.startswith('AguaChecker') else ROOT / 'rocq') / (name + '.v')

def check(name, compiler, environment):
    assert name in MODULES
    LOGS.mkdir(exist_ok=True)
    number = 1
    while (LOGS / f'{name}-attempt{number:02d}.log').exists():
        number += 1
    stem = LOGS / f'{name}-attempt{number:02d}'
    path = source(name)
    digest = sha(path)
    shutil.copyfile(path, stem.with_suffix('.v'))
    shutil.copyfile(path, BUILD / path.name)
    command = [str(compiler), '-coqlib', str(NATIVE / 'linux-coqlib')] + [item for directory in PRIOR_ROOTS for item in ['-R',str(directory),'ConLeche']] + ['-R','.','ConLeche',path.name]
    free, percentage = memory()
    preserve_prelaunch_observation(name, digest, free, percentage)
    assert free >= LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'], 'prelaunch cap plus floor'
    assert percentage >= LIMITS['host_memory_free_percentage']
    subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())], check=True, capture_output=True)
    started = time.monotonic()
    peak, minimum, min_percentage = 0, free, percentage
    stop, error, code = None, None, None
    with stem.with_suffix('.log').open('w', buffering=1) as log:
        log.write('EXACT_COMMAND ' + json.dumps(command) + '\nEXACT_ENVIRONMENT ' + json.dumps(environment, sort_keys=True) + '\n')
        log.write('GUARDS ' + json.dumps(LIMITS, sort_keys=True) + '\nSOURCE ' + digest + '\n')
        process = subprocess.Popen(command, cwd=BUILD, env=dict(os.environ, **environment), stdout=log, stderr=log)
        try:
            while process.poll() is None:
                sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(process.pid)], text=True, capture_output=True)
                if sample.returncode == 0 and sample.stdout.strip():
                    peak = max(peak, int(sample.stdout.strip()))
                elif process.poll() is None:
                    raise RuntimeError('RSS sampling failed for a live compiler: ' + sample.stderr.strip())
                free, percentage = memory()
                minimum, min_percentage = min(minimum, free), min(min_percentage, percentage)
                elapsed = time.monotonic() - started
                if peak > LIMITS['rss_kib'] or minimum < LIMITS['host_actually_free_kib'] or min_percentage < LIMITS['host_memory_free_percentage'] or elapsed > LIMITS['seconds']:
                    stop = {'rss_kib': peak, 'host_actually_free_kib': free, 'host_memory_free_percentage': percentage, 'seconds': elapsed}
                    log.write('RESOURCE STOP ' + json.dumps(stop) + '\n')
                    break
                time.sleep(LIMITS['sampling_seconds'])
        except BaseException as exception:
            error = repr(exception)
            log.write('MONITOR ERROR ' + error + '\n')
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
            code = process.wait()
        elapsed = round(time.monotonic() - started, 2)
        print('X64_NATIVE_FIRSTCHECK_ACTUAL_EXIT', name, code, elapsed, flush=True)
        result = {'module': name, 'source_sha256': digest, 'compiler_sha256': sha(compiler), 'exit_code': code,
                  'seconds': elapsed, 'peak_rss_kib': peak, 'minimum_host_actually_free_kib': minimum,
                  'minimum_host_memory_free_percentage': min_percentage, 'resource_stop': stop, 'monitor_error': error,
                  'guards': LIMITS, 'command': command, 'environment': environment}
        if code == 0 and not stop and not error:
            assert sha(path) == digest and sha(BUILD / path.name) == digest
            result['object_sha256'] = sha(BUILD / (name + '.vo'))
            log.write('COMPILED ' + name + ' SOURCE ' + digest + ' OBJECT ' + result['object_sha256'] + '\n')
        log.write(json.dumps(result, sort_keys=True) + '\n')
    result['log_sha256'] = sha(stem.with_suffix('.log'))
    stem.with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    if code or stop or error:
        raise SystemExit(1)

parser = argparse.ArgumentParser()
parser.add_argument('--compile', action='store_true')
parser.add_argument('modules', nargs='*', choices=MODULES)
args = parser.parse_args()
prior,provenance = verify()
compiler,environment = configuration(provenance)
if not args.compile:
    print(json.dumps({'status':'metadata only; no compiler or host/process probe launched',
                     'prior_pairs':5677,'prior_checkpoint_sha256':sha(PRIOR),
                     'additional_imports':0,'prospective_cumulative_pairs':5680,
                     'compiler':str(compiler),'compiler_sha256':sha(compiler),
                     'provenance_sha256':sha(PROVENANCE),'guards':LIMITS,
                     'source_hashes':{name:sha(source(name)) for name in MODULES},
                     'reviewed_original_source_hashes':{name:entry['sha256'] for name,entry in json.loads(SOURCE_CHECKPOINT.read_text())['sources'].items()},
                     'environment':environment},indent=2))
else:
    assert args.modules
    for name in args.modules:check(name,compiler,environment)
    verify()
