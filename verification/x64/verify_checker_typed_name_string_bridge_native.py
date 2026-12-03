#!/usr/bin/env python3
"""Check three string byte/RSlice bridge targets over accepted5677, preserving guards."""
import argparse, ast, collections, fcntl, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT.parent / '.proof-native'
PARENT = ROOT / 'verification/x64/verify_checker_string_utf8_converse_native.py'
with PARENT.open('rb') as parent_stream:
    fcntl.fcntl(parent_stream.fileno(),48,1)
    assert hashlib.file_digest(parent_stream,'sha256').hexdigest() == 'ceb01db6f01bdf1c9cce201d2ab5916ef9add5c633a9bcc410ae736567b9ad02'
spec = importlib.util.spec_from_file_location('string_parent', PARENT)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
base, digest, memory, write = parent.base, parent.digest, parent.memory, parent.write
GUARDS, CATEGORIES = parent.GUARDS, parent.CATEGORIES
PRIOR = ROOT / 'verification/x64/checker-string-utf8-converse-checkpoint.json'
POLICY = ROOT / 'verification/logs/x64-typed-name-string-bridge-small-kernel-policy-review.json'
PROPOSAL = ROOT / 'verification/logs/x64-typed-name-string-bridge-native-audit-proposal.json'
OBJECTS = NATIVE / 'x64-typed-name-string-bridge5680'
LIMITS = dict(seconds=45, rss_kib=393216, host_actually_free_kib=1048576,
              host_memory_free_percentage=50, sampling_seconds=0.05)
GROUPS = [('x64-typed-name-string-bridge-native-firstcheck-attempts.json', 'fe7faf14128d5624f1d56e7a275c06a81f6cd46f675864cbda85e97332376014', 'x64-typed-name-string-bridge-work', ['AguaLArenaTypedNameStringBytes', 'AguaLArenaNameStringSlices', 'AguaLArenaNameStringSlicesAppend'], 1, 0)]
TARGETS = [name for _,_,_,names,_,_ in GROUPS for name in names]
INPUT_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-checkpoint.json': '78e7d71bb26ed0128fc159dfbe0f86e278f7e568eaeee2d3de9672f454cb5c60', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-review.json': 'a450557e96fe48904518769078e0bf5b290daa98587452649e76c614e13e6016', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_string_utf8_converse_native.py': '1b7ab005436057f61fb9a8926bb115c7518ac79d3aea613084830da54ef64954', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-string-utf8-converse-checkpoint.json': 'cbc03260a31c9c8c5e78a34d5c9db642699d83c1210fb924208df088f5e63d01', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-root-endpoint-review.json': 'fa00edd606c5f5e90386ad07c772bd037f9550ac696429958ca6fa552c2061b4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-plan.json': 'a762adb50e887edcfd013e3430b4068bc9222d49950c0db9d96e9c1b9e613d03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrStore.lean': '800021e6a578caac5923c409b9dec23a681d929c3f068100b49b48838cc6f6f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/ArenaRel.lean': '2e80fd046fb3b051600a2987d69fba236d203ee535f49c5d9314f929f9d28b8b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Store.lean': '50debe5495062a876310838a45951f28235ed38cfb048debb836a23506153656', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/WF.lean': '05bb9b1316f924ceb8fa78273b19d668f873bf234d983c7034be2da8fe2e265d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Denote.lean': '820e49b23cb8685c5bdd11df47ff95089fc78308820fcc8c4466c58e4f1ba2bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Monad.lean': 'f3a88164ac9102cc4d057eba639489c2ed407d9d2e96f1e2eaab592d0340f8ff', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Prelude.lean': '3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Data/String/Defs.lean': 'd7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaTypedNameStringBytes.v': '2be2db19c5c5fb6248b3da11eada329c5a44356b68b803fdfd2913ce6bd578fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaNameStringSlicesAppend.v': 'a1afff708c308c83f545603a4a388f6b165fca01a9cb997695f192783e44bf1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppend.v': 'dfc1441f659dfd84c237ed7179f3513f522d0211e574eafc3060522cc5656512', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendContracts.v': '63350d373e7c73f7837494514332160fa504947060db0f8591991edbc7496a2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendControl.v': '1366762691d18d884be5ba94710492d7b66756e8bed9422a7a484b6421d3c4f8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendFields.v': 'f1a9aa5bd390bf01300d1cfed199da488b88de51b0844bcf5bccfb50eb29668e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendOtherCount.v': 'b5cdb86e9f75fb46ebaca4c751b12e3c18f62c3c28a4efdd156e472ddfb05160', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendRecordRoom.v': 'afaa8ef3f5c1327ce51f2ba8fd3299bf728946f10819ba4eb34e785191f0f0f4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaInitialLevels.v': '8ff8182951a62f01a6627e858dc95276d4afceccf4755573aa8ab900d006fbda', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaInitialStorage.v': '63ab1f3faa787ed5ee26610cdf51195e84396901e4aa13331eeed39bacff47fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBounded.v': '42706ab06e43a9fc3a911fb91bb20963780f48220088f821ae14526a6edf0e29', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringMatch.v': 'e7aa3a9f06aa7bdbcf303066ee4ee19a7c4210025e5da3d994daaddf1a10441e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedAppend.v': '78151fc692dbb12f06b5012076740c9f1bd40566a340c00b1e9bfbb8d95a861b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedObservations.v': '3da0e896e5a10de4f5f5c92f2655a9e8c63b06756d8c668008c9018757d72d87', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedPool.v': '1230275f133d391830929fa6b84e021570fa018139e63c9d5d87c796529e581e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemaArrays.v': '94789b4eb2915da6c975f7102ebf149c358821ff2db58a6c0ca74e6b38a0ce5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSlots.v': '56f005a1814774fd9b248180ca0c3ecd5968db005b69eb1f51164c2e698906e5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameIntern.v': '837732fca463c0e8785fdfbed3a18ae0bc62ed4169ef06938bb905408ce5895d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringArenaFrame.v': 'eb22271fa5e376235dce006eb47997b53e113275c96cacafa03893bcbd1b3d3e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringWriteFrame.v': '293a19b2ff3f622e7ecd6fb65c5ed7ca0d1d197265bc7003fe5436e35b7c061c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Scan.v': 'cb8e377fdf484e7c8735df85c539880e70306b4e23076eff318644a0a2188f9c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8DecodeEncode.v': '7e1c10dd1c1ebdb6246926d91b2f06f742b19f9d2204dfaf46911ea0c485e676', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-originals/ScanUtf8DecodeEncode.v': 'f3e1a6c9059b0833ef2d445729ff0518b3b161bb660c6356067f50039d8b568e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-source-checkpoint.json': 'ab8da08a53b00accfc26a40da3b2142ac6a16dc1e4c225041b162cc67e4d0e56', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Encode.v': 'efbb7fdc42bcf68d17885c65687edabb516f2d30b73122037be3a5adc433577d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Roundtrip.v': 'bfe4dbf6152eef88b7fab02bcb0f1a2283a634631675519f49bf02438b626c2a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d'}
SCOPE = 'Exact valid UTF8 name bytes and word equality/roundtrip; typed-store string validity preservation; full source RSlice live and persistent-offset clauses; structural/frame/string-write/concrete four-field append preservation. Source hash remains abstract and separate from physical FNV. Actual allocating string interner/caller query discharge, promotion/reset physical lifetimes, parser/inductives/quotients/checker/HOL/Main, compiler/ABI/ISA native endpoint and final recursive audits remain open.'


def clean(text):
    return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)

def frozen_source(name):
    original = ROOT / 'verification/logs/x64-typed-name-string-bridge-originals' / (name + '.v')
    assert clean(original.read_text()) == clean((ROOT / 'rocq' / (name + '.v')).read_text()), name

def evidence():
    for path, expected in INPUT_PINS.items():
        assert digest(Path(path)) == expected, path
    assert digest(PRIOR) == 'cbc03260a31c9c8c5e78a34d5c9db642699d83c1210fb924208df088f5e63d01'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and not prior['full_port_complete']
    audit = prior['audit']
    assert audit['exit_code'] == 0 and audit['resource_stop'] is None and audit['monitor_error'] is None
    assert audit['all_four_assumption_categories_empty']
    assert digest(Path(audit['kernel_log'])) == audit['kernel_log_sha256']
    raw = Path(audit['kernel_log']).read_text()
    assert all(re.search(re.escape(label) + r'\s*<none>', raw) for label in CATEGORIES)
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5677 and set(previous).isdisjoint(TARGETS)
    assert len(prior['canonical_object_stores']) == 26
    seen = set()
    for store in prior['canonical_object_stores']:
        assert seen.isdisjoint(store['pairs'])
        seen.update(store['pairs'])
        assert {name: previous[name] for name in store['pairs']} == store['pairs']
        directory = Path(store['directory'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        base.check_pairs(directory, store['pairs'])
    assert seen == set(previous)
    base.check_files({**prior['files'], **prior['supplemental_files']})
    provenance = base.runtime(prior['installed_library_inventory'])
    compiler = Path(provenance['prefix']) / 'bin/coqc'
    targets, archives, work = {}, [], {}
    for filename, expected, directory, names, failures, stops in GROUPS:
        archive_path = ROOT / 'verification/logs' / filename
        assert digest(archive_path) == expected
        archive = json.loads(archive_path.read_text())
        base.check_files(archive['files'])
        assert archive['ordered_targets'] == names
        for copy, raw_pin in archive['durable_copy_sources'].items():
            assert digest(ROOT/copy) == raw_pin['sha256']
            assert digest(Path(raw_pin['path'])) == raw_pin['sha256']
        attempts = ROOT / archive['attempt_directory']
        succeeded, tried, failed, successful_records, failures_seen = {}, [], 0, {}, []
        for record in sorted(attempts.glob('*-attempt*.json')):
            q = json.loads(record.read_text())
            name = q['module']; assert name in names and q['guards'] == LIMITS
            assert digest(record.with_suffix('.v')) == q['source_sha256']
            assert digest(record.with_suffix('.log')) == q['log_sha256']
            assert q['compiler_sha256'] == digest(compiler)
            assert q['environment'] == prior['compilation']['environment']
            command = [str(compiler),'-coqlib',str(NATIVE/'linux-coqlib')]
            for store in prior['canonical_object_stores']:
                command += ['-R',store['directory'],'ConLeche']
            command += ['-R','.','ConLeche',name+'.v']
            assert q['command'] == command
            assert q['monitor_error'] is None and q['resource_stop'] is None
            assert q['peak_rss_kib'] <= LIMITS['rss_kib'] and q['seconds'] <= LIMITS['seconds']
            assert q['minimum_host_actually_free_kib'] >= LIMITS['host_actually_free_kib']
            assert q['minimum_host_memory_free_percentage'] >= LIMITS['host_memory_free_percentage']
            tried.append((name,q['source_sha256']))
            if q['exit_code'] == 0:
                assert name not in succeeded
                assert 'Closed under the global context' in record.with_suffix('.log').read_text()
                succeeded[name] = {k:q[k] for k in ['source_sha256','object_sha256']}
                successful_records[name] = str(record.relative_to(ROOT))
            else:
                assert q['exit_code'] == 1
                assert record.name == 'AguaLArenaTypedNameStringBytes-attempt01.json'
                failed += 1; failures_seen.append(str(record.relative_to(ROOT)))
        good, stopped = [], 0
        for path in sorted((attempts/'prelaunch-observations').glob('*.json')):
            q = json.loads(path.read_text())
            assert q['unchanged_limits'] == LIMITS
            assert digest(Path(q['helper_path'])) == q['helper_sha256']
            assert q['required_prelaunch_actually_free_kib'] == LIMITS['rss_kib'] + LIMITS['host_actually_free_kib']
            mem = q['memory_sample']
            admits = mem['host_actually_free_kib'] >= q['required_prelaunch_actually_free_kib'] and mem['host_memory_free_percentage'] >= LIMITS['host_memory_free_percentage']
            assert admits == (q['captured_free_meets_floor'] and q['captured_percentage_meets_floor'])
            if admits: good.append((q['module'],q['source_sha256']))
            else: stopped += 1
        assert collections.Counter(good) == collections.Counter(tried)
        assert failed == failures == 1 and stopped == stops == 0 and set(succeeded) == set(names)
        assert archive['compiler_attempts'] == len(tried) == 4
        assert archive['compiler_successes'] == len(succeeded) == 3
        assert archive['ordinary_failure_records'] == failures_seen and archive['ordinary_failures'] == 1
        assert archive['prelaunch_stops'] == archive['resource_stops'] == archive['monitor_errors'] == 0
        assert archive['deadline_guard_stops'] == archive['rss_guard_stops'] == archive['host_memory_guard_stops'] == archive['superseded_successes'] == []
        directory = NATIVE/directory
        assert {p.stem for p in directory.glob('*.vo')} == set(names)
        base.check_pairs(directory,succeeded)
        for name,pair in succeeded.items():
            frozen_source(name)
            assert digest(ROOT/'rocq'/(name+'.v')) == pair['source_sha256']
            assert successful_records[name] == archive['successful_targets'][name]['selected_receipt']
            assert pair == {k:archive['successful_targets'][name][k] for k in pair}
            targets[name] = pair; work[name] = directory
        archives.append((archive_path,archive))
    assert set(targets) == set(TARGETS) and len(TARGETS) == 3
    assert digest(POLICY) == 'b6042a97967ca560d9f2cc88cf4c30eec9dfe961f1b189673eb617c5c9349a80'
    policy = json.loads(POLICY.read_text())
    assert policy['guards'] == GUARDS and policy['actual_free_admission_kib'] == 1835008
    return prior,previous,targets,archives,work,provenance


def configuration(manifest, provenance):
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    for directory in manifest['native_checked_object_roots']:
        command += ['-R', directory, 'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS: command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return dict(status='prepared for independent review; no checker launched', source_object_pairs=5680,
        prior_pairs=5677, new_targets=TARGETS, candidate_manifest_sha256=digest(OBJECTS/'checkpoint.json'),
        module_inventory_sha256=digest(OBJECTS/'modules.json'), native_checker=dict(path=command[0],sha256=digest(Path(command[0]))),
        command=command, native_environment=manifest['compilation']['environment'], guards=GUARDS,
        helper_path=str(Path(__file__).relative_to(ROOT)), helper_sha256=digest(Path(__file__)),
        native_provenance_sha256=digest(base.PROVENANCE), native_runtime_artifacts_verified=3705,
        byte_identical_linux_libraries=703, platform=dict(system=platform.system(),machine=platform.machine(),macos=platform.mac_ver()[0],rocq='9.2.0',ocaml='5.4.1'),scope=SCOPE)

def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous, targets, archives, work, provenance = evidence()
    files = {**prior['files'],**prior['supplemental_files']}
    for path, archive in archives:
        files.update(archive['files']);files[str(path.relative_to(ROOT))] = digest(path)
    for path in [PRIOR,PARENT,POLICY,Path(__file__)]:files[str(path.relative_to(ROOT))] = digest(path)
    files.update({os.path.relpath(path,ROOT):expected for path,expected in INPUT_PINS.items()})
    base.check_files(files)
    OBJECTS.mkdir()
    for name in TARGETS:
        for suffix in ['.v','.vo']:
            dest = OBJECTS/(name+suffix)
            with (work[name]/dest.name).open('rb') as source_stream, dest.open('xb') as target_stream:
                fcntl.fcntl(source_stream.fileno(),48,1)
                shutil.copyfileobj(source_stream,target_stream,65536)
            dest.chmod(0o444)
    canonical = prior['canonical_object_stores'] + [dict(directory=str(OBJECTS),kind='three exact valid-string byte and full-RSlice bridge source targets',pairs=targets)]
    manifest = dict(scope=SCOPE, full_port_complete=False, audit_pending=True,
        audit_kind='three fresh targets with exact accepted5677 dependency reuse; no additional imports',
        dependency_count=5677, dependencies=previous, prior_audited_pair_count=5677,
        imported_module_count=0, imported_modules={}, newly_compiled_module_count=3, newly_compiled_modules=targets, targets=targets,target_modules=TARGETS,
        manual_target_modules=TARGETS,generated_target_modules=[],canonical_object_stores=canonical,
        native_checked_object_roots=[s['directory'] for s in canonical],object_store_scope='Twenty-seven disjoint stores; all three fresh targets explicitly kernel checked.',
        files=files,supplemental_files={},installed_library_inventory=prior['installed_library_inventory'],
        compilation=dict(compiler=prior['compilation']['compiler'],compiler_sha256=prior['compilation']['compiler_sha256'],
            environment=prior['compilation']['environment'],successful_targets=targets,attempt_archives={str(p.relative_to(ROOT)):digest(p) for p,_ in archives}),
        recursively_rechecked_standard_roots=prior['recursively_rechecked_standard_roots'],rocq_version=prior['rocq_version'],
        prior_checkpoint=str(PRIOR.relative_to(ROOT)),prior_checkpoint_sha256=digest(PRIOR),
        kernel_policy_review=str(POLICY.relative_to(ROOT)),kernel_policy_review_sha256=digest(POLICY),final_recursive_audit_required=True)
    write(OBJECTS/'checkpoint.json',manifest);write(OBJECTS/'modules.json',list(previous)+TARGETS)
    proposal=configuration(manifest,provenance);write(PROPOSAL,proposal)
    print('PREPARED_NATIVE5680_METADATA_ONLY; no checker launched')

def review():
    prior, previous, targets, archives, work, provenance = evidence()
    manifest=json.loads((OBJECTS/'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert manifest['dependencies']==previous and manifest['targets']==targets
    assert manifest['imported_module_count']==0 and manifest['imported_modules']=={}
    assert manifest['newly_compiled_module_count']==3 and manifest['newly_compiled_modules']==targets
    expected=prior['canonical_object_stores']+[dict(directory=str(OBJECTS),kind='three exact valid-string byte and full-RSlice bridge source targets',pairs=targets)]
    assert manifest['canonical_object_stores']==expected
    assert manifest['native_checked_object_roots']==[s['directory'] for s in expected]
    assert {p.stem for p in OBJECTS.glob('*.vo')}==set(TARGETS)
    base.check_pairs(OBJECTS,targets);base.check_files(manifest['files'])
    names=json.loads((OBJECTS/'modules.json').read_text())
    assert len(names)==len(set(names))==5680 and set(names)==set(previous)|set(targets)
    proposal=json.loads(PROPOSAL.read_text())
    assert {k:v for k,v in proposal.items() if k!='preparation_host_memory'}==configuration(manifest,provenance)
    return manifest,proposal

def audit():
    manifest, proposal = review()
    before = memory()
    number = 1
    while (OBJECTS / f'prelaunch-observation{number:02d}.json').exists():
        number += 1
    write(OBJECTS / f'prelaunch-observation{number:02d}.json',
          {'status': 'Before admission; no checker launched', 'memory': before,
           'guards': GUARDS, 'helper_sha256': digest(Path(__file__)),
           'required_actually_free_kib': GUARDS['host_actually_free_kib_floor'] + GUARDS['rss_limit_kib']})
    print('PRESERVED_KERNEL_PRELAUNCH', json.dumps(before, sort_keys=True), flush=True)
    assert before['host_actually_free_kib'] >= GUARDS['host_actually_free_kib_floor'] + GUARDS['rss_limit_kib']
    assert before['host_memory_free_percentage'] >= GUARDS['host_memory_free_percentage_floor']
    subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())], check=True, capture_output=True)
    number = 1
    while (OBJECTS / f'native-kernel-attempt{number:02d}.log').exists():
        number += 1
    log_path = OBJECTS / f'native-kernel-attempt{number:02d}.log'
    receipt = OBJECTS / f'native-checkpoint-attempt{number:02d}.json'
    assert not receipt.exists()
    started = time.monotonic()
    peak, minimum, min_percentage = 0, before['host_actually_free_kib'], before['host_memory_free_percentage']
    stop, error = None, None
    with log_path.open('w', buffering=1) as log:
        log.write('EXACT_COMMAND ' + json.dumps(proposal['command']) + '\nEXACT_ENVIRONMENT ' + json.dumps(proposal['native_environment'], sort_keys=True) + '\n')
        log.write('GUARDS ' + json.dumps(GUARDS, sort_keys=True) + '\n')
        process = subprocess.Popen(proposal['command'], cwd=OBJECTS, env=dict(os.environ, **proposal['native_environment']), stdout=log, stderr=log)
        try:
            while process.poll() is None:
                sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(process.pid)], text=True, capture_output=True)
                if sample.returncode == 0 and sample.stdout.strip():
                    peak = max(peak, int(sample.stdout.strip()))
                elif process.poll() is None:
                    raise RuntimeError('RSS sampling failed for a live checker: ' + sample.stderr.strip())
                current = memory()
                minimum = min(minimum, current['host_actually_free_kib'])
                min_percentage = min(min_percentage, current['host_memory_free_percentage'])
                elapsed = time.monotonic() - started
                if peak > GUARDS['rss_limit_kib'] or minimum < GUARDS['host_actually_free_kib_floor'] or min_percentage < GUARDS['host_memory_free_percentage_floor'] or elapsed > GUARDS['additional_time_limit_seconds']:
                    stop = dict(current, rss_kib=peak, seconds=elapsed)
                    log.write('RESOURCE STOP ' + json.dumps(stop) + '\n')
                    break
                time.sleep(GUARDS['sampling_seconds'])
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
        print('X645680_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
        log.write(f'EXIT {code} seconds {elapsed} peakRSSKiB {peak} minimumActuallyFreeKiB {minimum} minimumFreePercentage {min_percentage}\n')
    text = log_path.read_text()
    empty = all(re.search(re.escape(label) + r'\s*<none>', text) for label in CATEGORIES)
    success = code == 0 and stop is None and error is None and empty and not re.search(r'(^|\n)(?:Error:|Fatal error:)', text)
    manifest['audit'] = {'exit_code': code, 'seconds': elapsed, 'peak_rss_kib': peak,
                         'minimum_host_actually_free_kib': minimum, 'minimum_host_memory_free_percentage': min_percentage,
                         'all_four_assumption_categories_empty': empty, 'resource_stop': stop, 'monitor_error': error,
                         'command': proposal['command'], 'kernel_log': str(log_path), 'kernel_log_sha256': digest(log_path)}
    manifest['audit_pending'] = not success
    manifest['audit_environment'] = proposal['native_environment']
    manifest['audit_checker'] = proposal['native_checker']
    manifest['audit_platform'] = proposal['platform']
    manifest['audit_guards'] = GUARDS
    manifest['native_audit_proposal'] = str(PROPOSAL.relative_to(ROOT))
    manifest['native_audit_proposal_sha256'] = digest(PROPOSAL)
    manifest['preserved_pending_candidate_manifest_sha256'] = proposal['candidate_manifest_sha256']
    manifest['supplemental_files'][str(PROPOSAL.relative_to(ROOT))] = digest(PROPOSAL)
    if success:
        review()
    write(receipt, manifest)
    print('NATIVE5680_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--prepare-only',action='store_true')
    group.add_argument('--review-only',action='store_true')
    group.add_argument('--audit',action='store_true')
    args=parser.parse_args()
    if args.prepare_only:prepare()
    elif args.review_only:
        review();print('REVIEWED_NATIVE5680_METADATA_ONLY; no checker launched')
    else:audit()
