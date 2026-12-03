#!/usr/bin/env python3
"""READY serial firstcheck recipe for three frozen string-writer modules over accepted5684.
Only --compile launches guarded compiler work; accepted checkpoint and root
review pins, frozen declaration surfaces and original limits are mandatory.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path
ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-typed-string-writer-work'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-typed-string-writer-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
PRIOR_ROOTS = []
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
SOURCE_CHECKPOINT = ROOT / 'verification/logs/x64-typed-string-writer-source-checkpoint.json'
SOURCE_REVIEW = ROOT / 'verification/logs/x64-typed-string-writer-independent-review.json'
READINESS = 'reviewed_ready_for_serial_compile'
ACCEPTED_PRIOR_SHA256 = '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
ACCEPTED_PRIOR_ROOT_REVIEW = {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-root-endpoint-review.json', 'sha256': 'd1ddeb72c760d2871be6e0512076a4107726158c6cda302f3749e8097eac6207'}
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
LAST_MEMORY_SAMPLE = None
MODULES = ['AguaLFrontStringCoreGrowth', 'AguaLFrontTypedStringQuery', 'AguaLFrontTypedStringLoaded']
EVIDENCE_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-string-writer-source-checkpoint.json': '16e15317eb2db1d6c3ebbe4178e0d120eac218027c8b42877a5fc9382f28de9a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-string-writer-independent-review.json': '64deccf6d302b23ed89e4523fe13a1d9d72458483f0526c22b863237da01ce23', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_string_push_native_v2.py': '5231c40458e960e4737c00594d5d6ab6c106b9fecbebf5f048a5e2e9c86580ef', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-string-projection-checkpoint.json': '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-root-endpoint-review.json': 'd1ddeb72c760d2871be6e0512076a4107726158c6cda302f3749e8097eac6207', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-firstcheck-plan-v2.json': '432533dafe0202a727a255997fde38ce1a01a5e6a78f16f8d7b374893fefc588', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-firstcheck-root-review-v2.json': 'd2aec6983d91ae429ddecce6427802d842e8eb55fe1e189729947eddb54231b5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-push-firstcheck-independent-review-v2.json': '458c0b76b1f789a3ee5b5f958e20906e05c2b25d001df9a6a950609009ab3789', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-independent-review-v2.json': '8a4b81b73623fa3ed30ca2506da64a307a43addb1c7fcfdb26ebb8eb609da19c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-correction-v2.json': '9443e24ace6b797c58ed8122701e0bae1264bccde9ea3568711a681fb8224d98', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-compiler-repair-review.json': '45b1fd96b30663d0a12bcf3990f00799e46fb0b7043d8846c8e4acdd6cf8375d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-string-writer-originals/AguaLFrontStringCoreGrowth.v': '45acc526fa88aa6b303978c65d4a50da5b13b67bba439e4c6db9dd34d2d6f6f7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-string-writer-originals/AguaLFrontTypedStringQuery.v': '565812ad073aca173a12934f350b09740dcad5d1f30c72c2284b798ee6801362', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-string-writer-originals/AguaLFrontTypedStringLoaded.v': '6f783da17319b69935c04afd3df1fda5bff5b561033ee1bf8500609b1c39a3ec', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Front/Unescape.lean': '8d3df99554f70cd869a3b2852c4b16eee81f6d87b424201112fbb9f04ef1a490', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Front/UnescapeLink.lean': '0679d7a7e28f96faa2b255f8832ccbdee7dabf8d39465b13a7867b9b304f6e1b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Scan/Str.lean': '0f1e6046bf69624eeff1acd042d6074fb27e63104146a9e7979605c2bc5ada14', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Scan/StrLink.lean': 'f6e8a6f8924527256fc42ea7e63f94ca8ea11df9c4f5d4198c3114b7d4e1e63e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/Pool.lean': '3929de219781c863e350d51da412736f7f441b8cd28cc837c008210d5e204e35', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/WhnfBase.lean': '03d6fe8ee953790dfb649b053f34f20abbae758f78c84486fdc5b0b7b93171b5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/con-agua-hol-light/artifact/staged/checker.prog': '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-string-bridge-checkpoint.json': '008adb1b9df755664ed21377eec093c8ace38104b8301077c5929d074d5ed71a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-root-endpoint-review.json': '1d3e12c66261973c1923295604fadbbf9172d633ab7b7d0c73a00e53b6563fed', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontEscapeLoop.v': 'e1b52b758b46b4dc5760e25f4f00dc3e743e0f44e5d1a920c2f9ac132aa5ef7f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontEscapeLoop.vo': '0b3e42947d2c8630ae16d8c4594805a1bdba4c627313f4557573ea5536696941', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontScanString.v': 'eb516b87968929e319b2a2f9b5a14092853d0a0da7fd3bd76b0b1d09ea23a2d4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontScanString.vo': 'e88e0b46fd1f3278b12466622771ba2dbafcd71010fc94487cfc9ec8a149a469', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontStrPut.v': 'b05f51a7c64d0a425845016f01369409c0dff27d4c0bd241339d32cb4b9f89ca', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerFrontStrPut.vo': 'f0ae0daf1972bf9221cb1a8e1d9e640d550cdcfd73b95cdacea8abcce893c11c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourceProgram.v': 'eda6ecdb4e21b01e8b02da71c8c679a5b083937fdbfcc585935e9ec86de9ba3e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaCheckerSourceProgram.vo': '7b9ce903549851c4df1ab856aac19c460696c81458b149b8e2eb48133a9d92c2', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaL.v': '80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaL.vo': 'd03a7a6d4fdaaaa54edd93aa81702aba3448fb3d22dbed56c1f3ec2753f796ef', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaMemory.v': '81f628e900636a09331a2b4d77995f42042f9a1f5b6caec41b9367e2e7875b28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaMemory.vo': 'a6772fb3d9c933346a8abad82f14be3d61220d4ea7b12c2c9d0973eeec41a2e0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraph.v': '8f83d1fe59c802dc702f3612ad6c83216a1c2672f9ca6a099a1fda64470eb084', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameGraph.vo': '5b7938f7ecec35af7295456c747554ce9b964bab3763215a81f298de5f8dd918', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStores.v': '3dc76decc731c8ad3ee3fb9d97a6d256143cf8c219f8caee74661172ebc6e960', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStores.vo': '8ce551d204f9e0a4460413cf1716589db5a92be184827e72e95b309fca2fe96c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlices.v': '9deeeb0d098f9d6bf006fde9896970b81958110674ac5a065f7268b0e6229abb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaNameStringSlices.vo': '57a4856de20a968f7cee19b9ac04b6b51ed9170ca54bb65e5e616b738562fe0b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPool.v': '4af1a199b89d76984fdc1a953655e5fe4a7a27538151d674d777cdc759640b3d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPool.vo': 'eeb1d1b43ae05c380d3088a2822b0f70add1ea64da74a9eae00c0892ff98b898', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolAddress.v': '80abbeaab78bbc7d43c763f4a03ce8d5bcbbb5747d1826ed207d8bfe629f9c24', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolAddress.v': '80abbeaab78bbc7d43c763f4a03ce8d5bcbbb5747d1826ed207d8bfe629f9c24', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolAddress.vo': 'c8caad4a4a4ee048e06a0344b4e7f37db8601d59023a8771ae7c5bc5cd30f890', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.v': '6dd2814cb394a46223b880d5626a20ef78b56559ca653c29f3d0b5a5e6c20009', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolPrefix.vo': 'dd9276f8363fb78e9e332ac0560d58aa7c4f1ff7b4ce284d7f8e92bde4a13fc3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-list-readability5581/AguaLCoreGrowth.v': '88eafbc2ff97b7ab1b19e1cf30b7f64c387883870485daf8b4e4481746391794', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-list-readability5581/AguaLCoreGrowth.vo': 'fa7c687765cbd2223c1553835114cb32641bf70e68f24f663938484e0b13e584', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontEscapeLoopCode.v': '14cd2a7413462912c96ca3eb05d2969021fca1312472b7b23578a315787da913', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontEscapeLoopCode.v': '14cd2a7413462912c96ca3eb05d2969021fca1312472b7b23578a315787da913', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontEscapeLoopCode.vo': 'cedff3d5bef28ff6f29007787510bfb90631752f750439236f4b51485d9f91d7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontEscapeTail.v': '46f9b875af764dba6d5df48287ca3d9a7e06e713f1258eafe7403d7a6cce2d6e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontEscapeTail.v': '46f9b875af764dba6d5df48287ca3d9a7e06e713f1258eafe7403d7a6cce2d6e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontEscapeTail.vo': '39482c4b996465cec8e5d82240a4320b827e9c52641dc884a1e11e082071d93d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontInputList.v': '86cd0e2e32461eaed3aef3df77adbc8d9bdbf0add7835a9ab78b1be6c3fcd80e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontInputList.v': '86cd0e2e32461eaed3aef3df77adbc8d9bdbf0add7835a9ab78b1be6c3fcd80e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontInputList.vo': 'a4c918f77fbbe5d2b1c20f3118e516954d1e5f38842aa6d525e340908fa0f373', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontInputSlice.v': '4c26a85dc948e1d641bd730df247075c748edd792a1ddaa807363aa864d939f9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontInputSlice.v': '4c26a85dc948e1d641bd730df247075c748edd792a1ddaa807363aa864d939f9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontInputSlice.vo': '2905bc4f04a3b6b581ef768a62c3ad86476133cdd55ef7af597baaea6226ced8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontPoolFinish.v': '14865aa3c85f387934ed588efffe3de44a5604618bc7252d6aff908fa58dff39', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontPoolFinish.v': '14865aa3c85f387934ed588efffe3de44a5604618bc7252d6aff908fa58dff39', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontPoolFinish.vo': '791b05b32599b0c23713ab2f93757a246d39eb54884703666fc00aa8e417e947', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontPoolRoom.v': '5a5e50fa832f66472fc8ba7f3b6268abda422f372b2d82358ee356265093fbe5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontPoolRoom.v': '5a5e50fa832f66472fc8ba7f3b6268abda422f372b2d82358ee356265093fbe5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontPoolRoom.vo': '799f870d3284d7922b81e7134ffb658230dc169a3081af31d7cf4a51f0e2f45e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontSourceScanStringReadout.v': 'ed7b78d509b99c8f8aa89fbdc4721578f36be52873433c897be4aa57bce3be52', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceScanStringReadout.v': 'ed7b78d509b99c8f8aa89fbdc4721578f36be52873433c897be4aa57bce3be52', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceScanStringReadout.vo': '38ed0637927cb32b2811ccae60bdb1c8f18e3acf66f4ff468000aa77caadc548', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontSourceStrPutOutput.v': '9caa205f2b17bf7bff4a40b91c0d73066e447c9492a048e4671f1bdf1b577fe5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceStrPutOutput.v': '9caa205f2b17bf7bff4a40b91c0d73066e447c9492a048e4671f1bdf1b577fe5', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceStrPutOutput.vo': 'a6a743148874cc5823c46e314b71fb05f8ba74f5a464518c0fdb8bd8a5950d39', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontSourceStringInterval.v': 'b1fc821f1fbe8d86bc70f26ccbc5ffe8773816dd295d9aa14ed74c688688add0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceStringInterval.v': 'b1fc821f1fbe8d86bc70f26ccbc5ffe8773816dd295d9aa14ed74c688688add0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontSourceStringInterval.vo': '404c7c221c9217cd1b1f53d6e3f6833c88f059fcfcf7083b73cdd5abe6b6a114', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStrPutAllocation.v': '91f09a09215ffac45451c1a3f7f53b43855bf63cf40fdce3714e30a744e83edb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutAllocation.v': '91f09a09215ffac45451c1a3f7f53b43855bf63cf40fdce3714e30a744e83edb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutAllocation.vo': '22011d763ea8cc076c273e383bb2108daae9f535b715f3b1a9576006b7b5149f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStrPutExecution.v': 'd51d2d23eb5bd7136eb56f2242e297c7b9fb878bb84866cbd7c101f5c4121799', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutExecution.v': 'd51d2d23eb5bd7136eb56f2242e297c7b9fb878bb84866cbd7c101f5c4121799', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutExecution.vo': '3e577cfcb43ac36e768b9c789e2d56f57b5a1523495d293808ebbd46b82ce680', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStrPutPool.v': 'a43f1f5213ca926500600790b67c86da4651c259352aff95474ba519691b2300', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutPool.v': 'a43f1f5213ca926500600790b67c86da4651c259352aff95474ba519691b2300', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStrPutPool.vo': '8812f1f6bbfe42c7d768f6c86f56c0885139606818bc246616b689daadb3127f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringNameFrame.v': '7087bb307bd2dc6343f135396635e5f4fcd871e7e568a5a29a5b13460098ff2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStringNameFrame.v': '7087bb307bd2dc6343f135396635e5f4fcd871e7e568a5a29a5b13460098ff2b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStringNameFrame.vo': 'be44f02d9c0817a6188f839d6f06dd948ca740df6015fdbc498efc5ae1f7f167', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLFrontStringWriteFrame.v': '293a19b2ff3f622e7ecd6fb65c5ed7ca0d1d197265bc7003fe5436e35b7c061c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStringWriteFrame.v': '293a19b2ff3f622e7ecd6fb65c5ed7ca0d1d197265bc7003fe5436e35b7c061c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLFrontStringWriteFrame.vo': '71bc66e79550c3339d749b6c7055f655bd88005df398a12d8b96cd8777eadf61', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection5684/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection5684/AguaLTypedNameStringQuery.vo': 'a90bcc2e99969e06c65d4add15bf1610cda6ef9fc5f97d31ae820f3802813920', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Scan.v': 'cb8e377fdf484e7c8735df85c539880e70306b4e23076eff318644a0a2188f9c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/Scan.v': 'cb8e377fdf484e7c8735df85c539880e70306b4e23076eff318644a0a2188f9c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/Scan.vo': '85d6181d61f94b0d4eade47a52c55610edd64f5466966a6dc325b90bf75ac6cb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanTypes.v': '3e0780b029b04c303c96d4fe2c39ef576a32e22d8cd8227451f50ab06b530874', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/ScanTypes.v': '3e0780b029b04c303c96d4fe2c39ef576a32e22d8cd8227451f50ab06b530874', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/ScanTypes.vo': 'e94befd6cb114710b42ec782472026cee4dd992539ef3c995cb4cdebaa01d616', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8DecodeEncode.v': '7e1c10dd1c1ebdb6246926d91b2f06f742b19f9d2204dfaf46911ea0c485e676', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/ScanUtf8DecodeEncode.v': '7e1c10dd1c1ebdb6246926d91b2f06f742b19f9d2204dfaf46911ea0c485e676', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/ScanUtf8DecodeEncode.vo': '011481e36609505e0bc1248317bdb9e9d77e7f4ec13f92d980e1e40a3144c1ea', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-string-utf8-converse5677/StringStorage.vo': '4a3fb79fc9a498656bae97215124437c89252c9ebaf9f2e2edcfec4e8423ea38', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/X64Words.v': 'afb35a6e27a05570bcd72e4645f0e38c359c3bdc0d0db339d2a0ced74758c12d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/X64Words.vo': 'ccf78b4be0bad8199f74701d58f3844370fbe951c500a13b5053c2684fab65bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaHandle.v': '3b4a7f3531e81f470c372578c7ea27806cbbd3639f182d1c07f5bde6f8ca3729', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaHandle.vo': '067f5d1c2a6a7c0bce0a30c4ba0766f124f9818135a9781e8ef95a554ddddc73', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePhysical.v': '89a45053df5f09192ff5ae55a31dc5fc26e1b8dd0e7e9ed7ae28b84c5d3798f1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePhysical.vo': 'e9a763a04c9d94c06cbe8ad9722f2d136854e77ac4100cf2c1a95be6583b827a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePoolBytes.v': '453776d4e123443c7b972a59f047c8426be0fa25873c35702fefcbb62049915d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNamePoolBytes.vo': '619d724f0ebf6984f16db92425f2a189b112536fcb5deb5bb8aa7a7b554e9650', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringHash.v': '73456d05dc1733796cfc69abc9f24e5bf12ae741a0ba00a6949c1fa5b5d22cb7', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringHash.vo': '75ee0a8bbb438cc42cec30356be6ce86946aa8cfae6bed1ec3864af8aed8f1ac', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRecord.v': 'ab132db1fd5b58d381e9f58a7fde1e0e35ee1ae57643f4635307a7b2ea1ec3d3', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaNameStringRecord.vo': '721d7f65161e8f09fb338065b2fb9bc4294f1c0f244d098862cb7923b06975f6', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolHash.v': '0bb0e49b63c2d5ad4991d09ff73b4cae42e2db090c42901eb9d0cc9b4ba3ab34', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolHash.v': '0bb0e49b63c2d5ad4991d09ff73b4cae42e2db090c42901eb9d0cc9b4ba3ab34', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolHash.vo': '7ce192eb74f73ae6e6a05975b051a24c00e7b337387fb335fe92d4bcc4a337e0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaPoolReadback.v': '9a37ca456c59e3a3c24149ee5badfb1a68ad37050a0f837c038412ed8115596f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolReadback.v': '9a37ca456c59e3a3c24149ee5badfb1a68ad37050a0f837c038412ed8115596f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaPoolReadback.vo': '6383bae3ef4947ec3760bfb62cbaaf05757d69fe11af2973a86ea2e6d3962f11', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchema.v': '2b7f445baafe8d0ac28c4cff3077e1bb2564d0dafa938eebc1ea6ef30dffd909', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchema.vo': '6e587d64dd96edce3f28b893635fd248a1464eaa3e559e4942768b3a5de03a5b', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemas.v': '24d81fbe9759424d446fcf6879aa8290ef9a3e875a90009efe79708e93c5b47d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-install-pins5377/AguaLArenaSchemas.vo': '8ad4204eafcc07c8a2dc823fd8e35f71bf72610a20a6e321741a4f3d3b3fc496', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaTypedNameStringBytes.v': '4dc02424b556f759848c239e202d0cb0053c697f6c085b7cd490cde90f59439a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-bridge5680/AguaLArenaTypedNameStringBytes.vo': 'b99f23692f252347d680fd7a508b6dca28cd754160b5eea06170ed9b7d281e28', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f'}
QUERY_NAMESPACE_CORRECTION = {'module': 'AguaLTypedNameStringQuery', 'original': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-originals/AguaLTypedNameStringQuery.v', 'sha256': '2a16e58ab7faa10a98c1bdc5494888ee221c671a8828a4ff2f8814c1f6aa4408', 'bytes': 3790}, 'corrected': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-originals-v2/AguaLTypedNameStringQuery.v', 'sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', 'bytes': 3832}, 'independent_review': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-projection-namespace-independent-review-v2.json', 'sha256': '8a4b81b73623fa3ed30ca2506da64a307a43addb1c7fcfdb26ebb8eb609da19c', 'bytes': 14018}, 'accepted5684_pair': {'source': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/AguaLTypedNameStringQuery.v', 'sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f'}, 'canonical_source': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection5684/AguaLTypedNameStringQuery.v', 'sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f'}, 'object': {'path': '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/x64-typed-name-string-projection5684/AguaLTypedNameStringQuery.vo', 'sha256': 'a90bcc2e99969e06c65d4add15bf1610cda6ef9fc5f97d31ae820f3802813920'}, 'accepted_pair': {'source_sha256': '88fc6bb3ce15784228c6722fa241f04e46ad6145c45414a86ec6e5e3e163740f', 'object_sha256': 'a90bcc2e99969e06c65d4add15bf1610cda6ef9fc5f97d31ae820f3802813920'}, 'status': 'accepted5684'}, 'scope': 'Historical writer checkpoint/review described Query as pending. Exact corrected Query is now accepted5684; original bytes and reviewed two-import correction remain separately pinned.'}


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
    assert review['source_counts']['modules'] == 3 and len(review['sources']) == 3
    reviewed = {Path(x['path']).stem: x for x in review['sources']}
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in MODULES:
        entry = checkpoint['sources'][name]
        original = Path(entry['original']['path'])
        assert sha(original) == entry['original']['sha256'] == entry['sha256']
        assert reviewed[name]['sha256'] == entry['sha256'] and reviewed[name]['original'] == entry['original']
        assert clean((ROOT/'rocq'/(name+'.v')).read_text()) == clean(original.read_text())
        for statement in entry['public_declarations']:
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
    assert len(available) == 5687
    prerequisites = {**checkpoint['direct_prerequisites'], **checkpoint['corrected_query_additional_prerequisites']}
    assert len(prerequisites) == 43
    for name, entry in prerequisites.items():
        assert name in pairs and sha(Path(entry['source']['path'])) == pairs[name]['source_sha256']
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
                     'additional_imports':0,'prospective_cumulative_pairs':5687,
                     'ordered_targets':MODULES,'guards':LIMITS},indent=2))
    raise SystemExit(0)
assert ACCEPTED_PRIOR_SHA256 and sha(PRIOR) == ACCEPTED_PRIOR_SHA256
PRIOR_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
prior,provenance = verify()
compiler,environment = configuration(provenance)
if not args.compile:
    print(json.dumps({'status':'metadata only; no compiler or host/process probe launched',
                     'prior_pairs':5684,'prior_checkpoint_sha256':sha(PRIOR),
                     'additional_imports':0,'prospective_cumulative_pairs':5687,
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
