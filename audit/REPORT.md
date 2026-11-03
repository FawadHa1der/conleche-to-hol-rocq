# Fidelity and proof audit — 2026-11-03

**Verdict: the repository is not a faithful, complete port of con-leche and con-agua.** Its original proof scripts pass, but that does not substantiate the advertised end-to-end guarantees. In particular, HOL Light machine-checks that this port's `SetTheory` predicate has no instance. Its consistency theorems therefore have impossible hypotheses.

This audit added counterexample proofs and evidence only. It did not repair the port, alter the original proof files, or publish changes to GitHub.

## Revisions examined

| Repository | Commit |
| --- | --- |
| conleche-to-hol-rocq | `aad90af9d4d0710759bdeb9bf1f989422a6bd036` |
| leanprover/con-leche | `e3fd221f1e43826653e210ff725fb2cc3e0d93f0` |
| leanprover/con-agua | `25e131275d8e9df910c725eb770326f10a25a04e` |

These were the fetched default-branch heads. The port does not pin the upstream versions it purports to translate. Con-agua itself vendors con-leche at `0d2f467bbe576f21e42ea861d246abef718f1c13` and con-ron at `97eead2d5b496f1017da5d11fe08bb1cb328eb7d`; that vendored dependency is distinct from con-leche's current head. See [revisions.json](revisions.json) for source URLs and fixture hashes.

## Verification actually performed

| Check | Result | Evidence |
| --- | --- | --- |
| Original eight Rocq modules and tests | PASS, unchanged | [Rocq log](evidence/rocq-original.log) |
| Standalone `coqchk -o` | PASS; no global axioms, type-in-type, unsafe fixpoints, or assumed positivity | Same log |
| Original HOL Light con-leche script and tests | PASS, unchanged | [HOL con-leche log](evidence/hol-leche-original.log) |
| Original HOL Light con-agua script and tests | PASS, unchanged | [HOL con-agua log](evidence/hol-agua-original.log) |
| Audit Rocq counterexamples | PASS; kernel-checked without global axioms | [Findings log](evidence/findings.log), [fixture proof log](evidence/upstream-fixture-counterexample.log) |
| Audit HOL theorem `~(?S. SetTheory S)` | PASS, no hypotheses, three standard HOL axioms | [Findings log](evidence/findings.log) |
| Upstream con-leche executable build | PASS, Lean 4.35.0 | [Build log](evidence/upstream-con-leche-build.log) |
| Upstream real fixture `ind_empty_idx.ndjson` | ACCEPTED, six declarations, verified mode | [Execution log](evidence/upstream-fixture.log) |

The isolated Linux ARM64 environment used Rocq 9.2, OCaml 5.4.1, and Debian's HOL Light `3.1.0+git20260619` package. This independently verifies the port on Rocq 9.2; it does not reproduce the README's specific Rocq 9.3 claim. Exact package versions are in [toolchain.txt](evidence/toolchain.txt). The original source scans also found none of their listed proof escape hatches.

## 1. Critical: HOL Light's set-theory hypothesis is contradictory

The [unchanged definition](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/hol-light/con_leche.ml#L130-L158) includes these three clauses at lines 140–142:

1. `x` belongs to `univ 0` iff every member of `x` equals `pt`.
2. `pt` has no members.
3. `pt` belongs to no universe, including `univ 0`.

By clause 2, every member of `pt` equals `pt`, vacuously. Clause 1 then gives `pt ∈ univ 0`, contradicting clause 3.

[hol_set_theory_counterexample.ml](hol_set_theory_counterexample.ml) proves, after loading the full unchanged con-leche formalization:

```text
AUDIT_SET_THEORY_IMP_FALSE: |- forall S. SetTheory S ==> false
AUDIT_NO_SET_THEORY: |- ~(exists S. SetTheory S)
AUDIT_AXIOM_COUNT: 3
```

The harness asserts an empty hypothesis list and the exact conclusion. Consequently, `MODEL_EXISTS`, `NO_FALSE_DECLARATION`, `CHECKERFILE_MODEL_EXISTS`, and `CHECKERFILE_NO_FALSE` provide no non-vacuous consistency assurance: each assumes this impossible predicate. The unconditional computational and transition theorems can still say something about their own simplified definitions.

This is a specification failure, not a bug in HOL Light's kernel. It also demonstrates why counting axioms cannot detect contradictory theorem premises. The same three-clause contradiction is **not** asserted here for the Rocq `SetTheory` class, which differs.

## 2. Critical: the ConAgua target is an abstract machine, not upstream x64 execution

The port introduces [custom instructions](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/con-agua-hol-light/con_agua.ml#L1128-L1144), including `X64_CallPhaseA`, `X64_CallPhaseBAll`, and `X64_CallPhaseBGroup`. Their [single-step semantics](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/con-agua-hol-light/con_agua.ml#L1207-L1218) directly invoke `lrun_entry1`, `lrun_entry2_all`, and `lrun_entry2_group`.

Those in turn execute special `LStagePhase*` operations that [call the high-level twin checker directly](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/con-agua-hol-light/con_agua.ml#L732-L747). `lexec` tests whether fuel is zero; it does not implement upstream's fuel-iterated interpreter. `Code_checkerFile` specifies a [16-entry map of these custom instructions](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/con-agua-hol-light/con_agua.ml#L1359-L1376). Registers use unbounded naturals; for example, `X64_AddImm` uses ordinary natural addition. `AbiCall` checks four abstract fields rather than the memory and word-level ABI contract.

Upstream instead [reads the actual committed `checker.s`](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAguaAsm/Checker.lean#L22-L23), defines [execution using Kraken's `step1 Host.exe`](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Compiler/Step.lean#L26-L30), proves general compiler simulation in `ConAgua/Compiler/Correct.lean`, and specifies [mapped buffers, stack, disjointness, and address bounds](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Final/Abi.lean#L31-L52).

No connection from the port's invented phase instructions to actual x64 instruction sequences or the upstream assembly is supplied. `COMPILE_CORRECT` verifies the small abstract driver; the name does not establish upstream compiler correctness. Fixing the set-theory contradiction alone would not fix this gap.

## 3. High: the parser rejects normal upstream input

The scanners in [Rocq](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/rocq/Frontend.v#L1606-L1686) and [HOL Light](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/hol-light/con_leche.ml#L6000-L6053) recognize only a few exact line templates. Merely declaring AST constructors and an `applyLine` evaluator does not make those records reachable from bytes.

Concrete Rocq proofs in [RocqFidelity.v](RocqFidelity.v) show rejection of the expression record `{"ie":0,"sort":0}` and a normal name record for `True`.

For an actual differential check, the freshly built upstream executable accepted `tests/e2e/ind_empty_idx.ndjson`. Its exact metadata header is saved in [upstream-header.json](upstream-header.json). [UpstreamFixture.v](UpstreamFixture.v) proves:

```coq
forall tail,
  runPipeline [upstreamHeader ++ 10 :: tail] = inl ErrParseError.
```

This covers the complete fixture, not merely its header in isolation. Thus upstream accepts a real file whose header forces rejection in the port. The README acknowledges a restricted scanner near its end, but that restriction contradicts its opening claim of a full verification pipeline port.

## 4. High: names are not faithfully translated

The port's `NStr` stores a natural number instead of a string. Its scanner maps both the JSON string `"False"` and the JSON string `"1"` to string identifier `1`. The audit proves that two records at distinct table indices therefore resolve to the same `falseName`.

This is an actual collision, not simply the omission of a general string parser. A faithful numeric interning scheme would need a checked, injective correspondence to source strings. The current byte scanner supplies no such correspondence.

## 5. High: ordinary inductives, Nat, and quotients are not fully ported

The [declaration checker](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/rocq/Frontend.v#L781-L847) accepts only a few block shapes. Constructor types must pass `checkSortTele`, which excludes the conventional nullary constructor type `Unit`. Recursor values are handled through checked RHS expressions rather than a full port of the inductive construction and computation rules.

The audit kernel-checks that:

- A simple inductive-plus-constructor Unit block returns `ErrUnsupported`.
- A constructor with type `Unit` fails `checkSortTele` even when Unit is installed.
- The built-in prelude has neither `Nat.zero` nor `Nat.succ`, and inference of the literal `0` fails in that environment.
- `DeclQuot QSound` is unsupported.

The model-extension proof [interprets sort-valued declarations using `empty`](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/rocq/MainTheorem.v#L290-L303), including the [BasisNat case](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/rocq/MainTheorem.v#L449-L452). This can support a sound reduced calculus, but it is not the intended natural-number or arbitrary inductive model of upstream. Proving a standalone least-fixed-point theorem does not establish its missing application to all accepted inductive declarations.

## 6. High: assumptions and refinements do not match upstream

Upstream's [SetTheory core](https://github.com/leanprover/con-leche/blob/e3fd221f1e43826653e210ff725fb2cc3e0d93f0/ConLeche/SetTheory/Core.lean) derives its additional set operations and laws. The Rocq port [puts many such laws into class fields](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/rocq/SetTheory.v#L49-L86), including graph application, dependent-product laws, and universe closure. There is no supplied construction deriving that whole interface from the same upstream hypothesis. `Print Assumptions` and `coqchk` do not list universally quantified class arguments as global axioms. The valid conclusion is therefore conditional soundness under the port's particular interface, not demonstrated equality of assumption strength.

Other omitted refinements include the [constant `decodePins`](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/aad90af9d4d0710759bdeb9bf1f989422a6bd036/con-agua-hol-light/con_agua.ml#L184-L187), which ignores its input bytes, and `preparePrelude`, which simply prepends declarations rather than implementing upstream's preparation and reuse logic. The theorem-correspondence table matches names, not a proved translation of the definitions they depend on.

## What must be completed before certification

1. Withdraw the full-port and actual-x64 claims while these gaps remain.
2. Rebuild the HOL set-model interface from explicit, upstream-equivalent foundations; prove its construction under the intended set-theory assumption. Removing one contradictory clause alone is not enough to validate the remaining definitions.
3. Pin both upstream sources, including con-agua's vendored con-leche/con-ron dependencies, and define the translation and semantic correspondence.
4. Implement the parser, injective names, preparation, pin handling, checker operations, inductives, and quotients; prove their refinement to the pinned upstream definitions.
5. Replace phase primitives with the actual low-level checker and compiler/assembly semantics, and connect the capstone to the concrete assembly artifact and ABI.
6. Require differential tests on upstream accepted and rejected fixtures, exact theorem/assumption checks, and kernel replay in CI. Tests supplement the refinement proofs; they do not replace them.

This is substantial unfinished verification work. The audit disproves the current full-fidelity claim; it does not claim to have found every defect, rebuilt all upstream proof modules, or established consistency of Rocq's assumed set-theory interface.

## Reproduction

After installing the versions recorded in [toolchain.txt](evidence/toolchain.txt), with `HOLLIGHT_DIR` pointing to the HOL Light source directory:

```sh
./rocq/verify.sh
./hol-light/verify.sh
./con-agua-hol-light/verify.sh
./audit/run-findings.sh
```

In this audit, `HOLLIGHT_DIR=/usr/share/hol-light`. The standard library and micromega plugin were installed separately as Debian's `libcoq-stdlib` and `libcoq-micromega-plugin`. The findings runner recompiles the unchanged HOL source in a fresh temporary directory instead of trusting a shared cached port module.

To reproduce the positive side of the input comparison in con-leche at the pinned revision:

```sh
lake build con-leche
.lake/build/bin/con-leche tests/e2e/ind_empty_idx.ndjson
```
