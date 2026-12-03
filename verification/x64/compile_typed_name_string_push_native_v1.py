#!/usr/bin/env python3
"""UNREADY serial firstcheck draft for four string-push modules.
No compile or host/process access is permitted until a separate reviewed version
pins the actual accepted5684 checkpoint and root endpoint review.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path
ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-typed-name-string-push-work'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-typed-name-string-push-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
PRIOR_ROOTS = []
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
SOURCE_CHECKPOINT = ROOT / 'verification/logs/x64-typed-name-string-push-source-checkpoint.json'
SOURCE_REVIEW = ROOT / 'verification/logs/x64-typed-name-string-push-independent-review.json'
READINESS = 'UNREADY_pending_accepted5684_and_independent_materialization_review'
ACCEPTED_PRIOR_SHA256 = None
ACCEPTED_PRIOR_ROOT_REVIEW = None
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
LAST_MEMORY_SAMPLE = None
MODULES = ['AguaLTypedNameStringInternModel', 'AguaLTypedNameStringInternPush', 'AguaLTypedNameStringInternSlices', 'AguaLTypedNameStringInternPushWF']
EVIDENCE_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-source-checkpoint.json': '4e7a859161491a3dfbe09388a734260be217c98253466accde9b2d09a7293441', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-independent-review.json': '491f2294ce780e8556ec1aa305676728cf323e69642b72732209319ab57df970', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_projection_native_v2.py': '952c699ed60b83243959b9f02fdcc30ac41eed51c7aa3957ab4efc27a02d30d2', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-string-bridge-checkpoint.json': '008adb1b9df755664ed21377eec093c8ace38104b8301077c5929d074d5ed71a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-root-endpoint-review.json': '1d3e12c66261973c1923295604fadbbf9172d633ab7b7d0c73a00e53b6563fed', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-source-checkpoint.json': '8112fedd4d5e4899911a0649fc4560b5d6155785f2ac700428ab2d5d44905429', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-independent-review-v2.json': '8a4b81b73623fa3ed30ca2506da64a307a43addb1c7fcfdb26ebb8eb609da19c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-correction-v2.json': '9443e24ace6b797c58ed8122701e0bae1264bccde9ea3568711a681fb8224d98', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1.json': '9181786075cb698e70b02f77a0d7715d5211f4c37a8831fcd8aa1a97d85655c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-firstcheck-plan-v2.json': '01ef46b0060df7718f2376bbd665e3636f9398c0a7eefb31a5326fd26f34515c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-originals/AguaLTypedNameStringInternModel.v': '8f667ba0f0a87fb8a0d27e5049d997d984d054ee15bd7bb0713832d8cdee5a24', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-originals/AguaLTypedNameStringInternPush.v': '1aebe4f0c4b2b5e8a021fcaccb1d7eb1b9a5779e274e1a01484b1b7f749cc030', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-originals/AguaLTypedNameStringInternSlices.v': 'dc7bde788ef1d4a82b7bc1499fd93b9a55b24302d62e85fd15a99161a2926ca7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-originals/AguaLTypedNameStringInternPushWF.v': '5737de783f0ca0898c1136505acd41a8d9a6bdd3f99c213e4567c2baa19731a9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrStore.lean': '800021e6a578caac5923c409b9dec23a681d929c3f068100b49b48838cc6f6f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/ArenaRel.lean': '2e80fd046fb3b051600a2987d69fba236d203ee535f49c5d9314f929f9d28b8b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Store.lean': '50debe5495062a876310838a45951f28235ed38cfb048debb836a23506153656', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/WF.lean': '05bb9b1316f924ceb8fa78273b19d668f873bf234d983c7034be2da8fe2e265d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Denote.lean': '820e49b23cb8685c5bdd11df47ff95089fc78308820fcc8c4466c58e4f1ba2bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Monad.lean': 'f3a88164ac9102cc4d057eba639489c2ed407d9d2e96f1e2eaab592d0340f8ff', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/X64Words.vo': 'ccf78b4be0bad8199f74701d58f3844370fbe951c500a13b5053c2684fab65bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaHandle.vo': '067f5d1c2a6a7c0bce0a30c4ba0766f124f9818135a9781e8ef95a554ddddc73', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchema.vo': '6e587d64dd96edce3f28b893635fd248a1464eaa3e559e4942768b3a5de03a5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemas.vo': '8ad4204eafcc07c8a2dc823fd8e35f71bf72610a20a6e321741a4f3d3b3fc496', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaTable.vo': '57ff31739564a089e0869e71271a253fdf3397a5df205b8127b42706c87bd5bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaRelation.v': '076208e98337e76b924cbe3291da390f64fd89221567bc52d2e68373044b88f3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaRelation.v': '076208e98337e76b924cbe3291da390f64fd89221567bc52d2e68373044b88f3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaRelation.vo': '89981b8fe8868824979c8c8fdc37e6e497548a1e824f54f02754383eedcec589', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraph.vo': '5b7938f7ecec35af7295456c747554ce9b964bab3763215a81f298de5f8dd918', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraphAppend.v': '063ec857537d86587311878b215f6134e4615ab0e2fd86c17cf1c88f94084559', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraphAppend.v': '063ec857537d86587311878b215f6134e4615ab0e2fd86c17cf1c88f94084559', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraphAppend.vo': '957220ab1fb9b2119fc24483c9f8694f9898c2a96201da06b72b3e4b0e9dc9f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePhysical.vo': 'e9a763a04c9d94c06cbe8ad9722f2d136854e77ac4100cf2c1a95be6583b827a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameFreshView.v': '16006321d4ce6e252aee0c09523e9bf3f01eb5db75fb3232fd20ea5857d6a3d7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameFreshView.v': '16006321d4ce6e252aee0c09523e9bf3f01eb5db75fb3232fd20ea5857d6a3d7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameFreshView.vo': 'c96abadae6be952461b72ed212911dbed8b4c298345cd753bd75c627e11a696b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStores.vo': '8ce551d204f9e0a4460413cf1716589db5a92be184827e72e95b309fca2fe96c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFreshDenotation.v': 'afab4a6899a1b3df83d5fab254ca9f35bf42986c5a702a780191c61a7d917968', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringFreshDenotation.v': 'afab4a6899a1b3df83d5fab254ca9f35bf42986c5a702a780191c61a7d917968', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringFreshDenotation.vo': 'eb9cc99763170b4117e329fa790f28471188c0f02c621bbf4b07bb6f1f0abda5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-arena5597/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-arena5597/AguaLArenaTypedNameLevelStore.vo': '06ce3dbfe24c67732b55bfaa4268b7e2962ed5d1cd97a05b56f3356463a56f81', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-store-wf5620/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-store-wf5620/AguaLArenaTypedNameOperations.vo': 'd4675f879161e6f0cf8d71cf607c2bbd0ee953962e4ee6881e68356cc4a8ea28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameProjection.v': 'e08cc9b32ae7e4fdd6d764cd2ea412b64dc0b83522e30318a57392d9b7cad73b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameProjection.v': 'e08cc9b32ae7e4fdd6d764cd2ea412b64dc0b83522e30318a57392d9b7cad73b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameProjection.vo': '1dab1f8caa502acf8d9b9043ea53e207d0d03cea08157af68ee10a5179204ba2', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameInternTables.vo': '82933074a4715d0ad8648ec7a0ad9dace208f611db8fbe0fa806927de5993337', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameInternAppend.vo': '99c622967be3d740e4e2f00d07c755c7354c9006f8e73f4be496aefab8d2182a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameIntern.v': '837732fca463c0e8785fdfbed3a18ae0bc62ed4169ef06938bb905408ce5895d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameIntern.v': '837732fca463c0e8785fdfbed3a18ae0bc62ed4169ef06938bb905408ce5895d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-intern-bridge5629/AguaLArenaTypedNameIntern.vo': '538584522f1c257a8be07c429ecc4086e4dcc57f3c4ce18e250ec524d892f422', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringProjection.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaL.vo': 'd03a7a6d4fdaaaa54edd93aa81702aba3448fb3d22dbed56c1f3ec2753f796ef', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLStage.v': '787571ccbd78f340f0fbc36916375515f67c924bceb7c597b5662c5fc577710d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLStage.v': '787571ccbd78f340f0fbc36916375515f67c924bceb7c597b5662c5fc577710d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLStage.vo': '5f9f538e3c443293a55ebe95dc09e1afc4928199a95d61f3053a7165874b2f26', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLMapSource.v': 'e64d56f55852a2fdb83bd6a7723f54e1e5f56bdecf3a7622cb7513cfd293ea9b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLMapSource.v': 'e64d56f55852a2fdb83bd6a7723f54e1e5f56bdecf3a7622cb7513cfd293ea9b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLMapSource.vo': '992d5dd90d9b1c1abb14639d6987b756d9c025a161fa0dfce29f2d4811a2d69f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendContracts.v': '63350d373e7c73f7837494514332160fa504947060db0f8591991edbc7496a2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppendContracts.v': '63350d373e7c73f7837494514332160fa504947060db0f8591991edbc7496a2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppendContracts.vo': '3c2ce0175e9fdc8ae2e6f7e9d31bd11a4d67c91ee75dc57f40efa172bd874c2c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaFindRenaming.v': '970f5dd94db09102f2c0d391ba57edd7b51de799480c828265aae59481e0fb99', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaFindRenaming.v': '970f5dd94db09102f2c0d391ba57edd7b51de799480c828265aae59481e0fb99', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaFindRenaming.vo': 'a1b481af5602db167ff354732bb23ecf592bf2899106d80e76cd610b878c9fed', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaGrowHash.v': 'e2cfbe949042895382f2d61e4bd3495d00130ea864abcdc5c3c2cff4f6a96801', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaGrowHash.v': 'e2cfbe949042895382f2d61e4bd3495d00130ea864abcdc5c3c2cff4f6a96801', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaGrowHash.vo': '3f0c7e86ea2eb7e5cbbe11ee7ba24d1eaa3d40954bbdaaf4b747e8aeab2eabee', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaGrowComplete.v': '32774be164df42e933609b07abd26eccfb4bde4f002614c3d7187391fa44c452', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaGrowComplete.v': '32774be164df42e933609b07abd26eccfb4bde4f002614c3d7187391fa44c452', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaGrowComplete.vo': 'd415b050fa8b06b5d8e606c3bfad672303b2862efa5c08e4a577496c688b5359', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePoolBytes.vo': '619d724f0ebf6984f16db92425f2a189b112536fcb5deb5bb8aa7a7b554e9650', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringHash.vo': '75ee0a8bbb438cc42cec30356be6ce86946aa8cfae6bed1ec3864af8aed8f1ac', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRelation.v': 'fc6ab44b9ebee44752bbdbd0f68718456aee85dde2e4be4f27ef1b8462e9611e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRelation.v': 'fc6ab44b9ebee44752bbdbd0f68718456aee85dde2e4be4f27ef1b8462e9611e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRelation.vo': '3163096312cc3de581c58bace913bac23f1000aa240a5b9858485950fc13cb3b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringPushCode.v': 'afb00390586500736048950b65aea821731a5aa16d5e7d6a303b2cb970ede76b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringPushCode.v': 'afb00390586500736048950b65aea821731a5aa16d5e7d6a303b2cb970ede76b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringPushCode.vo': '459f427c267135f7cffc9b0473537d44813ffca77c501a92a1adc4f24dbd2eb0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringPushPrefix.v': '528dfd371d4fffcf95459bce33d7c3d9acfd1f8e64a14030d7a4711b891fce9d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringPushPrefix.v': '528dfd371d4fffcf95459bce33d7c3d9acfd1f8e64a14030d7a4711b891fce9d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringPushPrefix.vo': 'dbd06e2ea5cbc3036121dad6bb8014952c7557d3f922cb5ab2c98a286e2f0d01', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringInternCode.v': 'e52cdbdc038f2aee7c4c3789f824109bb5c96b6218f6fc51c36f8aa2e94ca0d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringInternCode.v': 'e52cdbdc038f2aee7c4c3789f824109bb5c96b6218f6fc51c36f8aa2e94ca0d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringInternCode.vo': 'fff79fa16794f76226d933ada0baf24909c0731203b0596396b724a98c80ee24', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringCallStores.v': '0ec4c9ad8f304a99fb8005acf4fc700959fce90d1d5e9d2462573251eabfe076', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringCallStores.v': '0ec4c9ad8f304a99fb8005acf4fc700959fce90d1d5e9d2462573251eabfe076', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringCallStores.vo': 'f8c78393f5df7e871e862331b0ca1173d3764c5c1c25d8d5ec38d6acfcf16250', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProtectedObservations.v': '3da0e896e5a10de4f5f5c92f2655a9e8c63b06756d8c668008c9018757d72d87', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaProtectedObservations.v': '3da0e896e5a10de4f5f5c92f2655a9e8c63b06756d8c668008c9018757d72d87', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaProtectedObservations.vo': '3e2f9a493268b2e58a8973cd9db0da271234911f06285c230f78c689de516bfc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/StringStorage.vo': '4a3fb79fc9a498656bae97215124437c89252c9ebaf9f2e2edcfec4e8423ea38', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaMemory.vo': 'a6772fb3d9c933346a8abad82f14be3d61220d4ea7b12c2c9d0973eeec41a2e0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemaArrays.v': '94789b4eb2915da6c975f7102ebf149c358821ff2db58a6c0ca74e6b38a0ce5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemaArrays.v': '94789b4eb2915da6c975f7102ebf149c358821ff2db58a6c0ca74e6b38a0ce5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemaArrays.vo': '2b82194f78a16045e367b288703fbe59a6666ba5c94118b492b3afbd1e2aaa74', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppend.v': 'dfc1441f659dfd84c237ed7179f3513f522d0211e574eafc3060522cc5656512', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppend.v': 'dfc1441f659dfd84c237ed7179f3513f522d0211e574eafc3060522cc5656512', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppend.vo': '20c4662add4fd67fc9061909ce10b7e4db4d029a61e9d761850d55e9e29bd47c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendFrames.v': '887c08ab39e21b6f084f27c44195f6acf608cdb0d54fb4d48d0dd360b1dd414a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppendFrames.v': '887c08ab39e21b6f084f27c44195f6acf608cdb0d54fb4d48d0dd360b1dd414a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaAppendFrames.vo': 'fa38898b7869e3b0c1d862ce4b9743180cca6dc5dec412e721bc9946ac563015', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPool.vo': 'eeb1d1b43ae05c380d3088a2822b0f70add1ea64da74a9eae00c0892ff98b898', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRecord.vo': '721d7f65161e8f09fb338065b2fb9bc4294f1c0f244d098862cb7923b06975f6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlices.vo': '57a4856de20a968f7cee19b9ac04b6b51ed9170ca54bb65e5e616b738562fe0b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringSlicesAppend.v': 'a1afff708c308c83f545603a4a388f6b165fca01a9cb997695f192783e44bf1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlicesAppend.v': 'a1afff708c308c83f545603a4a388f6b165fca01a9cb997695f192783e44bf1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlicesAppend.vo': 'bed91a2c3cb1d15fd619c541f40942ac6d70fb6f8f15f7e6ebf534c8c329b7e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringCallFrame.v': 'a05fc84e592a2872967bba4a70837435ce3babc60ce0fe0814a73c60f4b7f19e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringCallFrame.v': 'a05fc84e592a2872967bba4a70837435ce3babc60ce0fe0814a73c60f4b7f19e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaStringCallFrame.vo': 'a78f2a154a03590f2489ab09d6b6ccab851ae9eda074c5183dc6300e6f1a9c6b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/Syntax.vo': '2765bde6172abb3fc8f5a497bf5d078ea4f666e3e7ae9f573293cb0fdf9ca845', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.vo': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-list-readability5581/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-list-readability5581/AguaLCoreGrowth.vo': 'fa7c687765cbd2223c1553835114cb32641bf70e68f24f663938484e0b13e584', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameMemorySyntax.v': '6922e20ccd34f82f7920e538a1f3ab114234db44a535b5641df9c206fcecaf83', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameMemorySyntax.v': '6922e20ccd34f82f7920e538a1f3ab114234db44a535b5641df9c206fcecaf83', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameMemorySyntax.vo': 'a72df366feeba492ce00561e2e74dd295aa05ec5564da469a189a551bd683e84', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameDenotation.vo': '30b705c9b3fb76014c65dacb1e71764c002f0297cca58a1ef56f4b4e89e9f588', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-concrete-denotation5611/AguaLArenaTypedNameRank.vo': '0131d92db9ade70f3a541d75c3b5285a81f267f2952590f91a9887a623e523d7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameWF.v': '6a948574907967b0c5401c456fe25e37c891b3c2db945fab58d9408e641e6a1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-store-wf5620/AguaLArenaTypedNameWF.v': '6a948574907967b0c5401c456fe25e37c891b3c2db945fab58d9408e641e6a1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-store-wf5620/AguaLArenaTypedNameWF.vo': '06db42e0beaed94dd42d6cdc834b072a4d5e26ea6b77f453a4a709a144d62005', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaTypedNameStringBytes.vo': 'b99f23692f252347d680fd7a508b6dca28cd754160b5eea06170ed9b7d281e28'}
QUERY_NAMESPACE_CORRECTION = {'module': 'AguaLTypedNameStringQuery', 'original': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v', 'sha256': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408'}, 'corrected': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v', 'sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f'}, 'independent_review': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-independent-review-v2.json', 'sha256': '8a4b81b73623fa3ed30ca2506da64a307a43addb1c7fcfdb26ebb8eb609da19c'}, 'scope': 'The exact two Require/Import PoolPrefix additions are already independently reviewed. Prospective5684 final source may have Proof/Qed-only changes; its accepted pair must be separately pinned before compile.'}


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
    assert review['all4_working_and_original_hashes_match']
    reviewed = {x['module']: x for x in review['frozen_sources']}
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in MODULES:
        entry = checkpoint['sources'][name]
        original = Path(entry['original']['path'])
        assert sha(original) == entry['original']['sha256'] == entry['sha256']
        assert reviewed[name]['sha256'] == entry['sha256'] and reviewed[name]['original'] == entry['original']
        assert clean((ROOT/'rocq'/(name+'.v')).read_text()) == clean(original.read_text())
        for statement in entry['exact_public_statements']:
            assert statement['statement'] in original.read_text()
            assert hashlib.sha256(statement['statement'].encode()).hexdigest() == statement['sha256']
    query = QUERY_NAMESPACE_CORRECTION
    assert sha(Path(query['original']['path'])) == query['original']['sha256']
    assert sha(Path(query['corrected']['path'])) == query['corrected']['sha256']
    assert clean((ROOT/'rocq'/(query['module']+'.v')).read_text()) == clean(Path(query['corrected']['path']).read_text())
    return checkpoint

def verify():
    checkpoint = verify_evidence()
    assert READINESS == 'reviewed_ready_for_serial_compile'
    assert ACCEPTED_PRIOR_SHA256 and sha(PRIOR) == ACCEPTED_PRIOR_SHA256
    assert isinstance(ACCEPTED_PRIOR_ROOT_REVIEW,dict) and set(ACCEPTED_PRIOR_ROOT_REVIEW) == {'path','sha256'}
    assert Path(ACCEPTED_PRIOR_ROOT_REVIEW['path']).is_absolute()
    assert EVIDENCE_PINS.get(ACCEPTED_PRIOR_ROOT_REVIEW['path']) == ACCEPTED_PRIOR_ROOT_REVIEW['sha256']
    assert sha(Path(ACCEPTED_PRIOR_ROOT_REVIEW['path'])) == ACCEPTED_PRIOR_ROOT_REVIEW['sha256']
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert sha(Path(prior['audit']['kernel_log'])) == prior['audit']['kernel_log_sha256']
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5684 and len(prior['canonical_object_stores']) == 28
    assert prior['native_checked_object_roots'] == list(map(str, PRIOR_ROOTS))
    assert prior['imported_module_count'] == 0 and prior['newly_compiled_module_count'] == 4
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
    assert len(available) == 5688
    assert len(checkpoint['direct_prerequisites']) == 53
    for name, entry in checkpoint['direct_prerequisites'].items():
        assert name in pairs and sha(Path(entry['path'])) == pairs[name]['source_sha256']
    assert sha(ROOT/'rocq/AguaLArenaPoolPrefix.v') == pairs['AguaLArenaPoolPrefix']['source_sha256']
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
if READINESS != 'reviewed_ready_for_serial_compile':
    assert not args.compile, 'UNREADY: accepted5684 checkpoint/root review and independently reviewed materialization required before compiler or host/process access'
    verify_evidence()
    print(json.dumps({'status':READINESS,'compiler_or_host_process_access':False,
                     'prospective_prior_pairs':5684,'accepted_prior_sha256':ACCEPTED_PRIOR_SHA256,
                     'additional_imports':0,'prospective_cumulative_pairs':5688,
                     'ordered_targets':MODULES,'guards':LIMITS},indent=2))
    raise SystemExit(0)
assert ACCEPTED_PRIOR_SHA256 and sha(PRIOR) == ACCEPTED_PRIOR_SHA256
PRIOR_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
prior,provenance = verify()
compiler,environment = configuration(provenance)
if not args.compile:
    print(json.dumps({'status':'metadata only; no compiler or host/process probe launched',
                     'prior_pairs':5684,'prior_checkpoint_sha256':sha(PRIOR),
                     'additional_imports':0,'prospective_cumulative_pairs':5688,
                     'compiler':str(compiler),'compiler_sha256':sha(compiler),
                     'provenance_sha256':sha(PROVENANCE),'guards':LIMITS,
                     'source_hashes':{name:sha(source(name)) for name in MODULES},
                     'reviewed_original_source_hashes':{name:entry['sha256'] for name,entry in json.loads(SOURCE_CHECKPOINT.read_text())['sources'].items()},
                     'query_namespace_correction':QUERY_NAMESPACE_CORRECTION,
                     'environment':environment},indent=2))
else:
    assert args.modules
    for name in args.modules:check(name,compiler,environment)
    verify()
