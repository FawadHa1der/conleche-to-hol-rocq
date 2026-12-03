# Cloud continuation obligation review

Reviewed starting commit `385e64f150e4ddb0a415c9cd060a5988fcdbda72` on
`complete-upstream-port`, using `CONTINUE.md`, `CLOUD_HANDOFF.json`, the current
boundary paragraphs and explicit remaining obligations in `STATUS.md`,
`RESULTS.json`, the named acceptance manifests, and the actual replay scripts.
This is source/evidence review, not Linux proof acceptance. `full_port_complete`
remains false. Historical status paragraphs are not independent current goals:
later checked boundaries supersede their earlier open items.

## Current boundaries and what must still be proved

| Area | Recorded checked boundary | Outstanding correspondence |
| --- | --- | --- |
| Main Rocq | 4,440 cumulative targets; last full recursive audit 3,299 | Selected worker wait/install/result/Main transitions, concrete runtime/reference/task identities, actor-to-thread/live-lane mapping, marked installation (`noMark=true` is still retained), IO errors, fairness/termination, and final integrated recursive audit. |
| HOL Light | Historical registry 446; stage1 ten exact closed exports | Fresh Linux runtime reconstruction; stage2 35 units/146 exports with actual state-delta and dependency audit; stage3 conditional 32-source/129-export plan; dynamic six-slot callbacks/knot; GraphRecKit, general inductive installation/projection-table typing and unrestricted declaration fold; native runtime and final integrated replay. |
| Con-agua source | 5,684 cumulative target-checked pairs; last generic recursive audit 2,181 | Allocating string interning and callers; transient scratch/persistent promotion and reset; primitive realization; complete reachable-state invariants; semantic CoreS/CoreRef and allocating guard/installed declaration/whole-fold composition; sufficient fuel and bounds. |
| Actual x64 endpoint | Concrete instruction/compiler/component results and artifact parsing | Whole source-checker/compiler/ABI/instruction encoding/ISA execution refinement for the exact upstream artifact. Parsed assembly, successful source-interpreter calls, and differential fixtures do not imply this endpoint. |
| Whole port | Primitive foundation and many semantic bridges recorded | Definition-level correspondence and capstones in both target systems, with parser/record/error behavior and real byte-input-to-machine-result linkage; final recursive audits retaining explicit primitive and metatheory premises. |

The latest Main manifest makes six remaining boundaries explicit. In particular,
reaching `WaitBoundary` does not execute mutex acquisition, stop/deferred-count
reads, condition wait, unlock or recursion. `InstallBoundary`, returning result
publication, `RegisterDrain`, and serial Main commit/cleanup/callback PCs remain
unintegrated. Finite observation intervals do not establish progress.

The distinct source pins remain standalone con-leche
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`, con-agua
`25e131275d8e9df910c725eb770326f10a25a04e`, its vendored con-leche
`0d2f467bbe576f21e42ea861d246abef718f1c13`, and con-ron
`97eead2d5b496f1017da5d11fe08bb1cb328eb7d`. The lock's port revision is the
original audited baseline, not the continuation HEAD.

## Immediate proof work after the Linux toolchain

The three writer modules are the cleanest independent pending batch:
`AguaLFrontStringCoreGrowth`, `AguaLFrontTypedStringQuery`, and
`AguaLFrontTypedStringLoaded`. Their reviewed recipe is
`verification/x64/compile_typed_string_writer_native_v1.py`; the root review
explicitly permits compilation over accepted5684 without pending push/intern
prerequisites. All three frozen source hashes match the checkout. The loaded
endpoint derives typed write/query, source-byte/UTF-8 validity, preserved names
and slice/mode conditions from actual successful `scan_string` and
`str_put_esc` source calls. Incoming invariants and successful invokes remain
premises; these theorems do not establish termination or native execution.

In parallel with planning (but serially for actual proof jobs), resume the four
push targets: `AguaLTypedNameStringInternModel`, `...InternPush`,
`...InternSlices`, and `...InternPushWF`. Only `InternSlices` differs from its
original source snapshot: the single tactic spacing change
`as[->|->]` to `as [-> | ->]`. Its current SHA256
`398885260c41ab6a5ae6ad4df664387d9852be40a23ffd807fce6944ca47b780`
matches the frozen prepared attempt02 source, which was not compiled locally.
Preserve the four historical attempts and five admission observations. New
Linux compiler success alone cannot advance the accepted boundary; independently
kernel check every new target against a verified rebuilt dependency closure.

The five full-interner and four caller drafts depend on genuine prerequisite
acceptance. Do not fill their fail-closed recipe fields with predicted counts.
Both promotion transport drafts match their frozen hashes, but structural
`Grow0`/`SlKeep` transport does not prove actual `pool_copy0` execution.
`pi_nstr` clearing CTL[1] while scratch rows remain requires a separately named
transient invariant and actual promote/dropScratch restoration of full NWF.

## Required replay targets and completion gate

`verify_all.sh --proofs-only` orchestrates `rocq/verify.sh`,
`hol-light/verify.sh`, `con-agua-hol-light/verify.sh`, and
`verification/x64/verify.sh`. The Rocq script builds fresh sources and runs
`coqchk`; the x64 script embeds the pinned assembly, compiles concrete components
and every generated artifact chunk, then kernel checks the named endpoints.
Its own final message explicitly leaves staged-checker/compiler correctness and
the final machine verdict open. HOL foundation-only readiness can also use
`hol-light/verify_core.sh`; it is not the full declaration/runtime endpoint.

The default `verify_all.sh` is intentionally a failing completion gate: after
all configured replay checks it returns exit 2. `--proofs-only` skips only that
final gate. Neither form is an exhaustive completeness specification.

Before correction, both modes stopped earlier with exit 1: the initial Rocq
grep matched 39 ordinary English comment words (`Parameter` or `Admitted`).
The exact failure is retained in `replay-preflight.log` and
`replay-preflight-result.json`; no compiler or kernel ran. The narrow correction
uses `verification/check_rocq_tokens.py` to ignore nested comments and Rocq
doubled-quote strings, including strings in comments, while rejecting the same
forbidden tokens in source. Malformed comments/strings fail closed. The HOL
gate and final completion exit 2 are unchanged. This lexical check is never a
replacement for kernel assumption auditing.

## Source and setup checks actually executed

`continuation-source-integrity.json` records SHA256 comparisons and the original
lexical matches. All 4,440 Main checkpoint sources match. Of 5,684 con-agua
checkpoint entries, all 4,556 present in `rocq/` match; 1,128 generated sources
are absent from that directory and require reconstruction/identity checks.
This does not say those sources are absent from every historical archive or
that any `.vo` can be reused. Writer 3/3 and promotion 2/2 sources match; push
3/4 match the original packet, with the reviewed spacing-only exception above.

Actual successful noncompiler checks:

- Rocq CLI usage matches pinned `Main.lean` exactly.
- All 24 generated Rocq Nat-pin data modules match their generators.
- HOL prelude embedding matches pinned upstream bytes.
- Nine lexical scanner regressions pass (direct script and unittest module), covering real forbidden tokens,
  repository comment examples, nesting, strings/doubled quotes, malformed
  input, and CLI rejection of forbidden/unreadable files.
- The new scanner passes all 8,676 current `rocq/*.v` files.

The successful command outputs and scanner/reference hashes are retained in
`source-preflight-validation.json`. No compile, kernel check, HOL proof replay,
native x64 execution, accepted-count change, or completion claim is made by
this review.

## Subsequent generated-source reconstruction

All 1,128 checkpoint-generated sources absent from `rocq/` have now been
reconstructed under `/workspace/.proof-native/linux-generated` using
`recover_conagua_sources.py`. The tested reusable command is:

```sh
python3 verification/cloud/recover_conagua_sources.py \
  --receipt verification/cloud/evidence/conagua-source-recovery-new-attempt.json
```

Choose a new receipt path for each execution. The helper refuses an existing
receipt and preserves conflicting output files. It pins the accepted5684
checkpoint, generators, local support imports and artifact inputs; it then
checks every generated source against the historical source SHA256 before
publication and rechecks inputs and outputs at completion.

The first complete attempt ran 778 generator commands and recovered 1,127
sources; the missing legacy generator `complete_driver_execution.py` did not
follow the normal `*_checker.py` naming convention. That incomplete attempt,
its runner, and a separate diagnosis are preserved. The corrected reusable
helper's second attempt ran 779 commands, all with exit zero, and recovered all
1,128 expected sources without a mismatch. An independent readback checked
786 input hashes, all 1,128 published source hashes, and 1,558 raw output logs.
See `conagua-all-source-recovery-v2.json` and
`conagua-all-source-recovery-review-v2.json`. The separately tested 129-source
writer prerequisite recipe and its receipts are also retained.

This closes source reconstruction only. Every generated source still needs
the appropriate fresh Linux compilation and independent kernel audit before
it can support a new proof acceptance boundary.
