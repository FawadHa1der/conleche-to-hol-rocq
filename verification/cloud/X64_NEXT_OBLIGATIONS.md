# Actual x64 continuation: source-only inventory

This inventory and `rocq/X64DeclineBytes.v` are preparation, not new proof acceptance. No compiler, proof tool, native checker or proof lock was used. Historical checkpoints, `STATUS.md`, `RESULTS.json`, and the completion flag are unchanged.

The fresh Linux `X64ArtifactAbi` replay checks 54 modules, including the exact 4,846,455-byte assembly source, its parsing, and the small-region decline path. Its `Host` premise supplies decoded instruction fetch and successor byte addresses. It does not obtain that map from the native ELF. The independent actual replay review explicitly preserves this boundary.

The historical compiler work is substantially stronger than the fresh 54-module boundary. Recursive compiler663 removes callee/body simulation premises; program712 supplies whole `compileProgram` execution; checker-compiler ties all 1,819 compiled functions and the trampoline to the exact assembly. Driver920 composes initialization, both real calls, guards and restored return. The four targets in `checker-complete-driver-checkpoint.json` reuse 1,228 audited dependencies and specialize all 35 actual driver directives, connecting `ca_start` to the original pre-inlining source runs under `Host` and physical `AbiCall`. These should be freshly replayed, not reimplemented. Their source-run result is not yet the final cached logical foundation result.

The original audit's fake `X64_CallPhaseA/B` machine is not a substitute for this chain. Rocq's scalar `X64.v` now has fixed-width words, byte-addressed memory and concrete instruction effects. The HOL actual-machine correspondence and the final accepted artifact theorem remain separate obligations.

## Unclosed boundaries and nearest work

| Boundary | Existing constructive result | Required next work |
| --- | --- | --- |
| Literal source → compiler instructions | Exact 1,819-function compilation, source interval inclusion, total driver specialization | Fresh Linux replay and exact generated-source/object correspondence; retain all source-stage obligations |
| Physical caller → source runs | ABI memory/layout construction and complete sequential driver theorem | Preserve real input/pin/zero-region/return-stack premises; close staged checker→arena→cached logical foundation, global invariants and sufficient execution bounds |
| ELF instruction bytes → fetch | No byte decoder or byte-backed executable found in the inspected scalar x64 modules/checkpoints | The bounded six-instruction decline-image draft described below |
| Scalar model → ISA execution | Scalar semantics transcribed from pinned Kraken; modeled undefined flags are universal nondeterminism | Independent encoding/operation review against an identified architectural specification or verified ISA model, then an explicit simulation; do not call a new decoder definition its own correctness proof |
| ELF/process → immutable model image | Actual pinned native ELF built and fixture-smoked, with hashes and independent receipt review | Loader/relocation/base mapping, executable byte identity and immutability, memory permissions/fault/canonical-address conditions and real harness ABI linkage |
| End-to-end release | Separate Rocq, HOL and native evidence | Every remaining correspondence plus fresh recursive/kernel/axiom/final artifact audits; keep `full_port_complete=false` |

Kraken's exact pinned `README.md` says that the model works with assembly and does not model encodability. The pinned upstream `ConAgua/AsmFile/Parse.lean` calls its assembly parser **trusted**, and the final theorem retains `Host`/`Code`. Therefore native instruction-byte realization is additional work required by this continuation; importing the upstream theorem does not discharge it.

## Bounded new module

The validated native ELF is a little-endian x86-64 PIE (`ET_DYN`), SHA256 `1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6`. `inspect_x64_decline_image.py` independently reads its ELF headers, symbol tables, readable/executable non-writable `PT_LOAD`, and relocation tables without running the binary. It extracts the 140 bytes from virtual address `0x198f36` (`ca_start`) through `0x198fc2` exclusive. No recorded dynamic relocation targets that interval. The image digest is `ed0500e3f9b4e5d361428de03b06276a344e0ec234a509970e1142ec7237796a`. The exact corresponding assembly excerpt is preserved with original line numbers.

| Offset | Actual bytes | Decoded instruction | Successor offset |
| ---: | --- | --- | ---: |
| 0 | `48 b8 10 00 00 00 b0 05 00 00` | `movabs rax,6253472382992` | 10 |
| 10 | `49 39 c1` | `cmp r9,rax` | 13 |
| 13 | `72 6e` | `jb +110`, target125 from successor15 | 15 |
| 125 | `48 c7 c0 00 00 00 00` | `mov rax,signExtend32(0)` | 132 |
| 132 | `48 c7 c2 01 00 00 00` | `mov rdx,signExtend32(1)` | 139 |
| 139 | `c3` | `ret` | 140 |

The draft implements these five encoding forms, checking immediate length and byte bounds, little-endian fields, signed relative8 and sign-extended immediate32. It computes the relative target and checks it equals the concrete decline label before lowering to the existing symbolic `JumpIf`. Unsupported instructions return `None`. Six computation lemmas and six derived fetch lemmas feed the existing `ev_movRI`, `ev_cmpRR`, `ev_branch`, `ev_ret`, `compared_below` and `returned_result` lemmas. Negative/truncated/unsupported computation cases are explicit source proof obligations too.

The proposed endpoint is `actual_image_declines_small_region`. Its premises are only nonnegative PIE load bias with no uint64 wrap through image end, actual region size below `driverNeed`, and the caller's loaded return word. It concludes the existing `DeclineResult` in the byte-backed partial executable: `(rax,rdx)=(0,1)`, return PC/SP and preserved other registers/data memory/vector registers. Decoded instruction equalities, successful compilation, phase results and endpoint equivalence are not premises. Every fetch used by this execution is computed from the literal image.

For PIE, runtime address is `loadBias + ELF_virtual_address`, not a file offset. The draft exposes `imagePC loadBias offset = W(loadBias + 0x198f36 + offset)`. `ImageFits` rules out uint64 wrap. It does not claim canonical x86 addresses or a successful Linux mapping; those belong to the process/ISA linkage. It does not manufacture a full `Host`: the branch's fallthrough is offset15, whereas the taken target is125, and the intervening instructions are outside this path's decoder coverage.

This is a theorem about an immutable code image interpreted by the existing scalar model. External extraction/hash checking binds the numeral list to the actual ELF; ELF extraction is not verified in Rocq, and no hash preimage theorem is claimed. The module does not link the code image to mutable data memory or native process instruction fetch. It neither executes the accepting checker path nor proves hardware behavior. These limits must remain in every result receipt.

## Review and subsequent validation

First review the exact opcode/REX/ModRM/immediate/relative-target interpretation, the raw ELF slice, the numeral list, and the absence of endpoint assumptions. Reviewers should distinguish independent architectural interpretation from self-consistency of the new decoder. Preserve this draft and all failed attempts before proof-only repairs.

The transitive local prerequisites are the six original sources already freshly checked in the artifact54 replay: `X64Words`, `X64`, `X64Parse`, `X64Proofs`, `X64Layout`, `X64Abi`. Their current source digests are checked against those actual compile receipts in the new inventory. A new isolated target can reuse those exact audited objects using the reviewed extension runner. A reasonable initial budget is one serial job, 2 GiB RSS, 7 GiB real reserve, 30-minute compile and 30-minute recursive kernel limits, no `RLIMIT_AS`; this is a proposal, not a measured peak. Root controls admission and the shared proof lock. Independent `coqchk` must recursively check the new target and all four unsafe-assumption categories, with exact source/object/library/receipt chains. No such job has run for this draft.

After successful source and kernel review, the next byte-level expansion should cover the rest of the actual 35-directive driver and its real rel32 calls, then concrete compiler regions. It must preserve byte-address successors, relative displacements, immediate width/sign-extension, REX/ModRM/SIB semantics and relocation facts. A full-file `Host` realization requires the entire reachable instruction encoding set and a separately justified ISA/loader relation; the six-instruction result alone cannot advance that gate.
