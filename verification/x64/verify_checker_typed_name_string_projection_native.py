#!/usr/bin/env python3
"""Check four exact string projection/query/finder/loaded targets over accepted5680.
The sole Query namespace correction is explicitly pinned; all guards are preserved.
"""
import argparse, ast, collections, fcntl, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT.parent / '.proof-native'
PARENT = ROOT / 'verification/x64/verify_checker_typed_name_string_bridge_native.py'
with PARENT.open('rb') as parent_stream:
    fcntl.fcntl(parent_stream.fileno(),48,1)
    assert hashlib.file_digest(parent_stream,'sha256').hexdigest() == 'a9fc1092b5e9b59bc51eea83021e0bba61091f91e8f341379a5b09281999f7c8'
spec = importlib.util.spec_from_file_location('string_projection_parent', PARENT)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
base, digest, memory, write = parent.base, parent.digest, parent.memory, parent.write
GUARDS, CATEGORIES = parent.GUARDS, parent.CATEGORIES
PRIOR = ROOT / 'verification/x64/checker-typed-name-string-bridge-checkpoint.json'
POLICY = ROOT / 'verification/logs/x64-typed-name-string-projection-small-kernel-policy-review.json'
PROPOSAL = ROOT / 'verification/logs/x64-typed-name-string-projection-native-audit-proposal.json'
OBJECTS = NATIVE / 'x64-typed-name-string-projection5684'
LIMITS = dict(seconds=45, rss_kib=393216, host_actually_free_kib=1048576,
              host_memory_free_percentage=50, sampling_seconds=0.05)
GROUPS = [('x64-typed-name-string-projection-native-firstcheck-attempts.json', 'b29cbfe8e8c831023612cf1cf9739ba089d551bc6faf7a52368b82f72060475a', 'x64-typed-name-string-projection-work', ['AguaLTypedNameStringProjection', 'AguaLTypedNameStringQuery', 'AguaLTypedNameStringFind', 'AguaLTypedNameStringLoaded'], 1, 0)]
TARGETS = [name for _,_,_,names,_,_ in GROUPS for name in names]
INPUT_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-source-checkpoint.json': '8112fedd4d5e4899911a0649fc4560b5d6155785f2ac700428ab2d5d44905429', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-independent-review-v2.json': '66cdda448f158dd0e6f941f16fb4fd275840bb86b9ce00489c4a1d0e00f72f5c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_bridge_native.py': '3b58bebd3d6a2d4e87d617d93700a0d31fb05c75cde08e8fbf14cccf71488190', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-string-bridge-checkpoint.json': '008adb1b9df755664ed21377eec093c8ace38104b8301077c5929d074d5ed71a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-root-endpoint-review.json': '1d3e12c66261973c1923295604fadbbf9172d633ab7b7d0c73a00e53b6563fed', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-plan.json': 'a762adb50e887edcfd013e3430b4068bc9222d49950c0db9d96e9c1b9e613d03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-source-checkpoint.json': '78e7d71bb26ed0128fc159dfbe0f86e278f7e568eaeee2d3de9672f454cb5c60', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-number-intern-checkpoint.json': 'c959b4c7c7a65984918740ad769d364c0229586d508968eaa73b5f8b2fbcdd5d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-number-intern-root-endpoint-review.json': '1802c3c8d7c2380d322ca5d8a4e54ada8e25775fd29afa88b03537a70e0b3a8f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/con-agua-hol-light/artifact/staged/checker.prog': '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrStore.lean': '800021e6a578caac5923c409b9dec23a681d929c3f068100b49b48838cc6f6f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/ArenaRel.lean': '2e80fd046fb3b051600a2987d69fba236d203ee535f49c5d9314f929f9d28b8b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Store.lean': '50debe5495062a876310838a45951f28235ed38cfb048debb836a23506153656', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/WF.lean': '05bb9b1316f924ceb8fa78273b19d668f873bf234d983c7034be2da8fe2e265d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Denote.lean': '820e49b23cb8685c5bdd11df47ff95089fc78308820fcc8c4466c58e4f1ba2bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/vendor/con-ron/ConRon/Arena/Monad.lean': 'f3a88164ac9102cc4d057eba639489c2ed407d9d2e96f1e2eaab592d0340f8ff', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Prelude.lean': '3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Data/String/Defs.lean': 'd7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerStringFind.v': '123e58fa15704d430cc4b72b5a6813d0df16f182ed94cf2600922169821915dc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerStringRead.v': '660078c52da7b27779948185974e5f44cdff43d445b8507827cbd43481860350', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourceProgram.v': 'eda6ecdb4e21b01e8b02da71c8c679a5b083937fdbfcc585935e9ec86de9ba3e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart028.v': 'fda1dd5dc40fd6bb22f4baf986c5df79919ee26f82c5ea4d49e69f94d8e68d3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart029.v': '794bf7e794ff6d2bcd908c9ee31301d0780192569ac9abb6379456ec34f70892', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourcePart038.v': '13cff81f6f9eef7bc9750a2c5219eafbb497ce2dac0035b326a2a8b8ce985a1a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/string_find_checker.py': 'c0066efdfc7a30b16b825e3a643a9d6434699419691c469683ab03da330083d5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/string_read_checker.py': 'f8004925227cd22d73805dc2474b5f2637c7a7b6a81981c2376571f9e2bc361e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringProjection.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringFind.v': 'fabb28d07b03c61ab32edfd71b564249cf8ff5f1a5e3dca63ef94f9b9bd1b2a5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringLoaded.v': '4b51b228b7e2b3d920e5e81feddd90b9e814a813318cee799472c025e8b3b6d8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandleWords.v': '2c5ec328b0f8c281bd68dbcadaa3594e7ad5f181182e2bbe49c9f0c35b574af7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTable.v': '1f403eb3421219edb5ae572b286111b5ef915f0fd242c1a56c1aefb022ef8fbc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTableMap.v': 'bf5fda71615ae054c507ba624456795a788accc409d1dcf1469c07af38795859', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraphAppend.v': '063ec857537d86587311878b215f6134e4615ab0e2fd86c17cf1c88f94084559', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameLevelStore.v': '148705f4bbf6c9225417c20fc00a66a1133bce96f1166a6689f09b27ec58f28b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameOperations.v': '55b7e04258f7d3fe0bcb160da8823f08f81168ee19a1102a93819bf13106aae0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameProjection.v': 'e08cc9b32ae7e4fdd6d764cd2ea412b64dc0b83522e30318a57392d9b7cad73b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternTables.v': '12a2f64d438d345d505d3cdfeb115fa1ee4e2b0c295386033a30f44432348b71', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameInternAppend.v': 'f910e28047d9712f2c205040da78f650366163609598aaa9d8e4c944ef9de1d0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedInternProjection.v': '6d1ab58e37f477b8c0a20321a50b6a887656370d237e942e33c23fe913110888', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolReadback.v': '9a37ca456c59e3a3c24149ee5badfb1a68ad37050a0f837c038412ed8115596f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolHash.v': '0bb0e49b63c2d5ad4991d09ff73b4cae42e2db090c42901eb9d0cc9b4ba3ab34', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-originals/AguaLArenaTypedNameStringBytes.v': '2be2db19c5c5fb6248b3da11eada329c5a44356b68b803fdfd2913ce6bd578fe', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Syntax.v': '9b0ddc0b37bc98869f79ec11c29857c9896fd2150317491b5529e8d9dcc071e7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemaIndex.v': '80ded17018711c1879ffd3889aa17929cd9a8f434af801e16523d48cf8bc7034', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaRelation.v': '076208e98337e76b924cbe3291da390f64fd89221567bc52d2e68373044b88f3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStoreProbe.v': '7100a0d1527871e930e1cebc264b2b4b59a12c9d8e19d57309f0dca8ffac6c8f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaProbeIndexBounds.v': 'a0452c149f75750ab12a93471b0273e37f414fc33f818a174cd054b9ce02a229', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaAppendStore.v': 'cccffb1a20ef3cc47963ee8c6a342a6b608970426896e048b32cebea2bae8bcc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringMatch.v': 'e7aa3a9f06aa7bdbcf303066ee4ee19a7c4210025e5da3d994daaddf1a10441e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRelation.v': 'fc6ab44b9ebee44752bbdbd0f68718456aee85dde2e4be4f27ef1b8462e9611e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameMemorySyntax.v': '6922e20ccd34f82f7920e538a1f3ab114234db44a535b5641df9c206fcecaf83', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringReadCode.v': 'c88bddc98943adca27104423230a672db9c253f7c931fdf44cae99f643946303', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindCode.v': '91d0ce2b5ead8b3a8759c069667e57f0c0acbdc83cc8c98cd29eeb9ae54df7bf', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindReady.v': 'c2c78a532e876028a54d36b34369cd05dd43c6439801c9105a65090dc31826bf', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindInvoke.v': '051a442271ec716e7ff7bbf6a46aea24277d973c5fde917f0c5d50fcf1b56ddb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaStringFindLogical.v': '646cb6a6279cd0804d35c50436e52577ed0e72cc548d29e1a7597b34ee4b9104', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameDenotation.v': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameRank.v': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameWF.v': '6a948574907967b0c5401c456fe25e37c891b3c2db945fab58d9408e641e6a1c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-proof-repair-review.json': '12c9927d1f78640beff3bddcb561b0cbe2d0e4d71cd23c7ced948b0c2c4995d5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-native-firstcheck-attempts.json': 'fe7faf14128d5624f1d56e7a275c06a81f6cd46f675864cbda85e97332376014', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_projection_native.py': '87f5d1daaaccdb2505f486f7f092358cd1cc60449cd1c2849f4b6b7fe5238d66', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-firstcheck-plan.json': '56323b3159db1a8b5395966a869b2e42a9b2430907322f8fd40cb62ed8f31f54', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-firstcheck-preparation-review.json': '901dde1178ce7dad183a5c4ec4fee1c0d15df36308945b7d39a60d6ec1f3762c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1.json': '9181786075cb698e70b02f77a0d7715d5211f4c37a8831fcd8aa1a97d85655c5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-correction-v2.json': '9443e24ace6b797c58ed8122701e0bae1264bccde9ea3568711a681fb8224d98', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.vo': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection-work/AguaLTypedNameStringProjection.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection-work/AguaLTypedNameStringProjection.vo': '6f78df516b245d384fdd1829406ff787abc7e5d78914bb6b7836beb3e4123e00', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.json': '8141eea78d08b9329f01e0e70aab1269fd746555f9c0ede0c25a386078ffd7c7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.log': 'c8056eef0b5989dc7d5a26a2f60ad160e67da44fac4bdba00ab3d171ea0554dc', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringProjection-attempt01.v': '30e887f3dc94016128da6a6d65c264511ca198a7b61a3ceb904108bdda7431ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/prelaunch-observations/AguaLTypedNameStringProjection-sample001.json': 'c7c713d6889af9823927ea8e37f1e4b6e2f40037bdef843dc88f26b46b39bee0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.json': '02d5343406226985b842c32a6cd90920869c2a4e75b576e8bce182a042c854ba', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.log': '4f8eecdb2c7397c411a06ae07b3b02ed23cff9dbb95c86f593fc822879a93a23', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/AguaLTypedNameStringQuery-attempt01.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-attempts-v1/prelaunch-observations/AguaLTypedNameStringQuery-sample001.json': 'c0926f92316f6f16f1946838c9c6a23adb405a4fad7f1d7d1d2c7236bf6a1905'}
SCOPE = 'Exact full typed string table projection, strict valid-UTF8 pool-word query relation, collision-safe finite actual finder/probe with unchanged whole state, and loaded source-call consequences from full NWF/NameStores/heap-denotation premises. Query receives only the independently reviewed explicit PoolPrefix namespace imports; physical FNV remains separate from opaque Lean String.hash. Actual allocating string interner/AM/caller query discharge, promotion/reset lifetimes, parser/inductives/quotients/checker/HOL/Main, compiler/ABI/ISA native endpoint and final recursive audits remain open.'


def clean(text):
    return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)

def frozen_source(name):
    original = ROOT / 'verification/logs/x64-typed-name-string-projection-originals' / (name + '.v')
    if name == 'AguaLTypedNameStringQuery':
        corrected = ROOT / 'verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v'
        assert digest(corrected) == '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f'
        needle = 'AguaLCoreGrowth AguaLArenaPoolReadback'
        assert original.read_text().count(needle) == 2
        assert original.read_text().replace(needle, needle + ' AguaLArenaPoolPrefix') == corrected.read_text()
        assert clean(corrected.read_text()) == clean((ROOT / 'rocq' / (name + '.v')).read_text()), name
    else:
        assert clean(original.read_text()) == clean((ROOT / 'rocq' / (name + '.v')).read_text()), name


def evidence():
    for path, expected in INPUT_PINS.items():
        assert digest(Path(path)) == expected, path
    assert digest(PRIOR) == '008adb1b9df755664ed21377eec093c8ace38104b8301077c5929d074d5ed71a'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and not prior['full_port_complete']
    audit = prior['audit']
    assert audit['exit_code'] == 0 and audit['resource_stop'] is None and audit['monitor_error'] is None
    assert audit['all_four_assumption_categories_empty']
    assert digest(Path(audit['kernel_log'])) == audit['kernel_log_sha256']
    raw = Path(audit['kernel_log']).read_text()
    assert all(re.search(re.escape(label) + r'\s*<none>', raw) for label in CATEGORIES)
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5680 and set(previous).isdisjoint(TARGETS)
    assert len(prior['canonical_object_stores']) == 27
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
                assert record.name == 'AguaLTypedNameStringQuery-attempt01.json'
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
        assert archive['compiler_attempts'] == len(tried) == 5
        assert archive['compiler_successes'] == len(succeeded) == 4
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
    assert set(targets) == set(TARGETS) and len(TARGETS) == 4
    assert digest(POLICY) == 'f19f3dcb3f0812e3927ccd010cc755c8533c374fc1c11fe3f3982de80791f595'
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
    return dict(status='prepared for independent review; no checker launched', source_object_pairs=5684,
        prior_pairs=5680, new_targets=TARGETS, candidate_manifest_sha256=digest(OBJECTS/'checkpoint.json'),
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
    canonical = prior['canonical_object_stores'] + [dict(directory=str(OBJECTS),kind='four exact string projection query finder loaded source targets',pairs=targets)]
    manifest = dict(scope=SCOPE, full_port_complete=False, audit_pending=True,
        audit_kind='four fresh targets with exact accepted5680 dependency reuse; no additional imports',
        dependency_count=5680, dependencies=previous, prior_audited_pair_count=5680,
        imported_module_count=0, imported_modules={}, newly_compiled_module_count=4, newly_compiled_modules=targets, targets=targets,target_modules=TARGETS,
        manual_target_modules=TARGETS,generated_target_modules=[],canonical_object_stores=canonical,
        native_checked_object_roots=[s['directory'] for s in canonical],object_store_scope='Twenty-eight disjoint stores; all four fresh targets explicitly kernel checked.',
        files=files,supplemental_files={},installed_library_inventory=prior['installed_library_inventory'],
        compilation=dict(compiler=prior['compilation']['compiler'],compiler_sha256=prior['compilation']['compiler_sha256'],
            environment=prior['compilation']['environment'],successful_targets=targets,attempt_archives={str(p.relative_to(ROOT)):digest(p) for p,_ in archives}),
        recursively_rechecked_standard_roots=prior['recursively_rechecked_standard_roots'],rocq_version=prior['rocq_version'],
        prior_checkpoint=str(PRIOR.relative_to(ROOT)),prior_checkpoint_sha256=digest(PRIOR),
        kernel_policy_review=str(POLICY.relative_to(ROOT)),kernel_policy_review_sha256=digest(POLICY),final_recursive_audit_required=True)
    write(OBJECTS/'checkpoint.json',manifest);write(OBJECTS/'modules.json',list(previous)+TARGETS)
    proposal=configuration(manifest,provenance);write(PROPOSAL,proposal)
    print('PREPARED_NATIVE5684_METADATA_ONLY; no checker launched')

def review():
    prior, previous, targets, archives, work, provenance = evidence()
    manifest=json.loads((OBJECTS/'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert manifest['dependencies']==previous and manifest['targets']==targets
    assert manifest['imported_module_count']==0 and manifest['imported_modules']=={}
    assert manifest['newly_compiled_module_count']==4 and manifest['newly_compiled_modules']==targets
    expected=prior['canonical_object_stores']+[dict(directory=str(OBJECTS),kind='four exact string projection query finder loaded source targets',pairs=targets)]
    assert manifest['canonical_object_stores']==expected
    assert manifest['native_checked_object_roots']==[s['directory'] for s in expected]
    assert {p.stem for p in OBJECTS.glob('*.vo')}==set(TARGETS)
    base.check_pairs(OBJECTS,targets);base.check_files(manifest['files'])
    names=json.loads((OBJECTS/'modules.json').read_text())
    assert len(names)==len(set(names))==5684 and set(names)==set(previous)|set(targets)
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
        print('X645684_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5684_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        review();print('REVIEWED_NATIVE5684_METADATA_ONLY; no checker launched')
    else:audit()
