#!/usr/bin/env python3
"""Serial firstchecks for four exact string projection/query/finder/loaded drafts.
Only --compile launches a compiler; metadata verification performs no host probe.
Version2 permits exactly the reviewed Query PoolPrefix import correction.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path
ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-typed-name-string-projection-work'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-typed-name-string-projection-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-typed-name-string-bridge-checkpoint.json'
PRIOR_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
SOURCE_CHECKPOINT = ROOT / 'verification/logs/x64-typed-name-string-projection-source-checkpoint.json'
SOURCE_REVIEW = ROOT / 'verification/logs/x64-typed-name-string-projection-independent-review-v2.json'
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
LAST_MEMORY_SAMPLE = None

QUERY_NAMESPACE_CORRECTION = {'module': 'AguaLTypedNameStringQuery', 'reference': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v', 'reference_sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', 'original_sha256': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408'}
EXTRA_ACCEPTED_PREREQUISITES = {'AguaLArenaPoolPrefix': {'module': 'AguaLArenaPoolPrefix', 'source': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v', 'sha256': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009'}, 'canonical_source': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.v', 'sha256': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009'}, 'object': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.vo', 'sha256': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3'}, 'accepted_pair': {'source_sha256': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', 'object_sha256': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3', 'audited_in': ['generic2181', 'expression5089']}, 'canonical_store': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377', 'used_identifier': 'PoolSliceLive', 'definition_lines': [12, 14], 'definition_source': 'm offset length :=\n  U offset+U length<=U(poolTop m) /\\\n  (U(poolTop m)<1099511627776 \\/ 1099511627776<=U offset \\/ U offset+U length<=U(poolSavedTop m)).'}}
MODULES = ['AguaLTypedNameStringProjection', 'AguaLTypedNameStringQuery', 'AguaLTypedNameStringFind', 'AguaLTypedNameStringLoaded']
EVIDENCE_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-source-checkpoint.json': '8112fedd4d5e4899911a0649fc4560b5d6155785f2ac700428ab2d5d44905429', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-independent-review-v2.json': '66cdda448f158dd0e6f941f16fb4fd275840bb86b9ce00489c4a1d0e00f72f5c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_bridge_native.py': '3b58bebd3d6a2d4e87d617d93700a0d31fb05c75cde08e8fbf14cccf71488190', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-string-bridge-checkpoint.json': '008adb1b9df755664ed21377eec093c8ace38104b8301077c5929d074d5ed71a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-root-endpoint-review.json': '1d3e12c66261973c1923295604fadbbf9172d633ab7b7d0c73a00e53b6563fed', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-plan.json': 'a762adb50e887edcfd013e3430b4068bc9222d49950c0db9d96e9c1b9e613d03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-checkpoint.json': '78e7d71bb26ed0128fc159dfbe0f86e278f7e568eaeee2d3de9672f454cb5c60', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-number-intern-checkpoint.json': 'c959b4c7c7a65984918740ad769d364c0229586d508968eaa73b5f8b2fbcdd5d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-number-intern-root-endpoint-review.json': '1802c3c8d7c2380d322ca5d8a4e54ada8e25775fd29afa88b03537a70e0b3a8f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/con-agua-hol-light/artifact/staged/checker.prog': '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrStore.lean': '800021e6a578caac5923c409b9dec23a681d929c3f068100b49b48838cc6f6f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/ArenaRel.lean': '2e80fd046fb3b051600a2987d69fba236d203ee535f49c5d9314f929f9d28b8b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Store.lean': '50debe5495062a876310838a45951f28235ed38cfb048debb836a23506153656', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/WF.lean': '05bb9b1316f924ceb8fa78273b19d668f873bf234d983c7034be2da8fe2e265d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Denote.lean': '820e49b23cb8685c5bdd11df47ff95089fc78308820fcc8c4466c58e4f1ba2bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Monad.lean': 'f3a88164ac9102cc4d057eba639489c2ed407d9d2e96f1e2eaab592d0340f8ff', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Prelude.lean': '3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Data/String/Defs.lean': 'd7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerStringFind.v': '123e58fa15704d430cc4b72b5a6813d0df16f182ed94cf2600922169821915dc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerStringRead.v': '660078c52da7b27779948185974e5f44cdff43d445b8507827cbd43481860350', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourceProgram.v': 'eda6ecdb4e21b01e8b02da71c8c679a5b083937fdbfcc585935e9ec86de9ba3e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart028.v': 'fda1dd5dc40fd6bb22f4baf986c5df79919ee26f82c5ea4d49e69f94d8e68d3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart029.v': '794bf7e794ff6d2bcd908c9ee31301d0780192569ac9abb6379456ec34f70892', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart038.v': '13cff81f6f9eef7bc9750a2c5219eafbb497ce2dac0035b326a2a8b8ce985a1a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/string_find_checker.py': 'c0066efdfc7a30b16b825e3a643a9d6434699419691c469683ab03da330083d5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/string_read_checker.py': 'f8004925227cd22d73805dc2474b5f2637c7a7b6a81981c2376571f9e2bc361e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringProjection.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringFind.v': 'fabb28d07b03c61ab32edfd71b564249cf8ff5f1a5e3dca63ef94f9b9bd1b2a5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringLoaded.v': '4b51b228b7e2b3d920e5e81feddd90b9e814a813318cee799472c025e8b3b6d8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandleWords.v': '2c5ec328b0f8c281bd68dbcadaa3594e7ad5f181182e2bbe49c9f0c35b574af7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTableMap.v': 'bf5fda71615ae054c507ba624456795a788accc409d1dcf1469c07af38795859', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraphAppend.v': '063ec857537d86587311878b215f6134e4615ab0e2fd86c17cf1c88f94084559', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameProjection.v': 'e08cc9b32ae7e4fdd6d764cd2ea412b64dc0b83522e30318a57392d9b7cad73b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedInternProjection.v': '6d1ab58e37f477b8c0a20321a50b6a887656370d237e942e33c23fe913110888', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolReadback.v': '9a37ca456c59e3a3c24149ee5badfb1a68ad37050a0f837c038412ed8115596f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolHash.v': '0bb0e49b63c2d5ad4991d09ff73b4cae42e2db090c42901eb9d0cc9b4ba3ab34', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaTypedNameStringBytes.v': '2be2db19c5c5fb6248b3da11eada329c5a44356b68b803fdfd2913ce6bd578fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemaIndex.v': '80ded17018711c1879ffd3889aa17929cd9a8f434af801e16523d48cf8bc7034', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaRelation.v': '076208e98337e76b924cbe3291da390f64fd89221567bc52d2e68373044b88f3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStoreProbe.v': '7100a0d1527871e930e1cebc264b2b4b59a12c9d8e19d57309f0dca8ffac6c8f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProbeIndexBounds.v': 'a0452c149f75750ab12a93471b0273e37f414fc33f818a174cd054b9ce02a229', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendStore.v': 'cccffb1a20ef3cc47963ee8c6a342a6b608970426896e048b32cebea2bae8bcc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringMatch.v': 'e7aa3a9f06aa7bdbcf303066ee4ee19a7c4210025e5da3d994daaddf1a10441e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRelation.v': 'fc6ab44b9ebee44752bbdbd0f68718456aee85dde2e4be4f27ef1b8462e9611e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameMemorySyntax.v': '6922e20ccd34f82f7920e538a1f3ab114234db44a535b5641df9c206fcecaf83', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringReadCode.v': 'c88bddc98943adca27104423230a672db9c253f7c931fdf44cae99f643946303', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindCode.v': '91d0ce2b5ead8b3a8759c069667e57f0c0acbdc83cc8c98cd29eeb9ae54df7bf', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindReady.v': 'c2c78a532e876028a54d36b34369cd05dd43c6439801c9105a65090dc31826bf', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindInvoke.v': '051a442271ec716e7ff7bbf6a46aea24277d973c5fde917f0c5d50fcf1b56ddb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindLogical.v': '646cb6a6279cd0804d35c50436e52577ed0e72cc548d29e1a7597b34ee4b9104', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameWF.v': '6a948574907967b0c5401c456fe25e37c891b3c2db945fab58d9408e641e6a1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-proof-repair-review.json': '12c9927d1f78640beff3bddcb561b0cbe2d0e4d71cd23c7ced948b0c2c4995d5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-native-firstcheck-attempts.json': 'fe7faf14128d5624f1d56e7a275c06a81f6cd46f675864cbda85e97332376014', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_projection_native.py': '87f5d1daaaccdb2505f486f7f092358cd1cc60449cd1c2849f4b6b7fe5238d66', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-firstcheck-plan.json': '56323b3159db1a8b5395966a869b2e42a9b2430907322f8fd40cb62ed8f31f54', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-firstcheck-preparation-review.json': '901dde1178ce7dad183a5c4ec4fee1c0d15df36308945b7d39a60d6ec1f3762c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1.json': '9181786075cb698e70b02f77a0d7715d5211f4c37a8831fcd8aa1a97d85655c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-correction-v2.json': '9443e24ace6b797c58ed8122701e0bae1264bccde9ea3568711a681fb8224d98', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.vo': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection-work/AguaLTypedNameStringProjection.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection-work/AguaLTypedNameStringProjection.vo': '6f78df516b245d384fdd1829406ff787abc7e5d78914bb6b7836beb3e4123e00', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.json': '8141eea78d08b9329f01e0e70aab1269fd746555f9c0ede0c25a386078ffd7c7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.log': 'c8056eef0b5989dc7d5a26a2f60ad160e67da44fac4bdba00ab3d171ea0554dc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/prelaunch-observations/AguaLTypedNameStringProjection-sample001.json': 'c7c713d6889af9823927ea8e37f1e4b6e2f40037bdef843dc88f26b46b39bee0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.json': '02d5343406226985b842c32a6cd90920869c2a4e75b576e8bce182a042c854ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.log': '4f8eecdb2c7397c411a06ae07b3b02ed23cff9dbb95c86f593fc822879a93a23', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/prelaunch-observations/AguaLTypedNameStringQuery-sample001.json': 'c0926f92316f6f16f1946838c9c6a23adb405a4fad7f1d7d1d2c7236bf6a1905'}
PREREQUISITE_PROOF_REPAIRS = [{'module': 'AguaLArenaTypedNameStringBytes', 'checkpoint_source_sha256': '2be2db19c5c5fb6248b3da11eada329c5a44356b68b803fdfd2913ce6bd578fe', 'accepted_source_sha256': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', 'original_path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaTypedNameStringBytes.v', 'public_content_unchanged': True}]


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
    assert review['immutable_originals_verified'] == 4
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in MODULES:
        entry = checkpoint['sources'][name]
        original = Path(entry['original']['path'])
        assert sha(original) == entry['original']['sha256'] == entry['sha256']
        assert review['sources'][name]['sha256'] == entry['sha256']
        assert Path(review['sources'][name]['original_path']) == original
        current_surface = clean((ROOT/'rocq'/(name+'.v')).read_text())
        original_surface = clean(original.read_text())
        if name == QUERY_NAMESPACE_CORRECTION['module']:
            reference = Path(QUERY_NAMESPACE_CORRECTION['reference'])
            assert sha(reference) == QUERY_NAMESPACE_CORRECTION['reference_sha256']
            corrected_surface = clean(reference.read_text())
            assert current_surface in [original_surface, corrected_surface]
            if args.compile:
                assert current_surface == corrected_surface, 'exact reviewed Query PoolPrefix import correction required before compilation'
        else:
            assert current_surface == original_surface
    for repair in PREREQUISITE_PROOF_REPAIRS:
        current = Path(checkpoint['direct_prerequisites'][repair['module']]['path'])
        assert sha(current) == repair['accepted_source_sha256']
        assert sha(Path(repair['original_path'])) == repair['checkpoint_source_sha256']
        assert clean(current.read_text()) == clean(Path(repair['original_path']).read_text())
    return checkpoint


def verify():
    checkpoint = verify_evidence()
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert sha(Path(prior['audit']['kernel_log'])) == prior['audit']['kernel_log_sha256']
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5680 and len(prior['canonical_object_stores']) == 27
    assert prior['native_checked_object_roots'] == list(map(str, PRIOR_ROOTS))
    assert prior['imported_module_count'] == 0 and prior['newly_compiled_module_count'] == 3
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
    assert len(available) == 5684
    assert len(checkpoint['direct_prerequisites']) == 47
    for name, entry in checkpoint['direct_prerequisites'].items():
        assert name in pairs and sha(Path(entry['path'])) == pairs[name]['source_sha256']
    assert set(EXTRA_ACCEPTED_PREREQUISITES) == {'AguaLArenaPoolPrefix'}
    for name, entry in EXTRA_ACCEPTED_PREREQUISITES.items():
        assert name in pairs and pairs[name] == entry['accepted_pair']
        assert sha(Path(entry['source']['path'])) == entry['source']['sha256'] == pairs[name]['source_sha256']
        assert sha(Path(entry['canonical_source']['path'])) == pairs[name]['source_sha256']
        assert sha(Path(entry['object']['path'])) == entry['object']['sha256'] == pairs[name]['object_sha256']
    assert len(set(checkpoint['direct_prerequisites']) | set(EXTRA_ACCEPTED_PREREQUISITES)) == 48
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
                     'prior_pairs':5680,'prior_checkpoint_sha256':sha(PRIOR),
                     'additional_imports':0,'prospective_cumulative_pairs':5684,
                     'compiler':str(compiler),'compiler_sha256':sha(compiler),
                     'provenance_sha256':sha(PROVENANCE),'guards':LIMITS,
                     'source_hashes':{name:sha(source(name)) for name in MODULES},
                     'reviewed_original_source_hashes':{name:entry['sha256'] for name,entry in json.loads(SOURCE_CHECKPOINT.read_text())['sources'].items()},
                     'prerequisite_proof_repairs':PREREQUISITE_PROOF_REPAIRS,
                     'query_namespace_correction':QUERY_NAMESPACE_CORRECTION,
                     'extra_accepted_prerequisites':EXTRA_ACCEPTED_PREREQUISITES,
                     'environment':environment},indent=2))
else:
    assert args.modules
    for name in args.modules:check(name,compiler,environment)
    verify()
