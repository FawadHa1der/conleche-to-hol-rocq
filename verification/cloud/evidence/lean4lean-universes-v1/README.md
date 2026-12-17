# A shared universe semantics and an executable disagreement

The [Rocq bridge](../../lean4lean/UniverseBridge.v) links the two existing
implementations in a separate namespace. It imports the original [Lean4Lean
sources](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq)
and [con-leche sources](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/514acbc43444bc68ce65951352aa2d963347b843/rocq).
Neither checker was modified. No new import enters the primary build.

## Why verdict agreement is too strong

Let `p` be universe parameter 0. Compare

- `a = succ p`
- `b = max 1 (imax (succ p) p)`

For p = 0 the left arm of max supplies 1. For p > 0 the right arm
supplies p + 1. In both cases a = b. The kernel checked this for
**every** valuation separately from reducing both executable calls.

| Compared expressions | Computed result in Rocq |
| --- | --- |
| LeanPort.level_equiv at fuel 7 | Accept true |
| ConLeche.UniverseCompare.isEquiv at its default fuel | Some false |

[The pinned upstream case order](https://github.com/leanprover/con-leche/blob/e3fd221f1e43826653e210ff725fb2cc3e0d93f0/ConLeche/Kernel/Level.lean#L86-L135)
helps explain the difference. After stripping the successor, the
comparison tries each arm of the maximum separately. Neither suffices
uniformly. Splitting on p inside the second arm cannot recover the
first. The [Lean4Lean normalizer](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Universes.v#L30-L91)
retains guarded terms. This is a conservative negative in the Rocq
comparison. It supplies no evidence of an unsound acceptance or a
misport. Neither upstream binary was run. A proof that depends on
identical verdicts for every pair on this common syntax would be false.

## What transports between the checkers

* `semantics_iff` identifies equality under all con-leche name valuations
  with Lean4Lean's list semantics. The translation uses numbered names.
  A single finite vector of sufficient width represents a valuation on
  both terms, even with gaps or repeated parameters.
* `comparison_sound` and `sort_rule` turn a positive answer from either
  checker on those encodings into a semantic equality, and with the two
  well-formedness proofs into a typed Lean4Lean sort equality.
  No empty-environment injectivity hypothesis is needed for this rule.
* `prop_exact` proves both directions for con-leche equality against
  level zero. This is relevant to the [worker memo trace](../../../../rocq/AguaLPendingGuardOrigin.v#L106-L115).
  That separate source lemma needs physical level reads, the pinned
  zero, valid memo entries, the invariant and a successful trace.
  Its composition with the bridge and its x64 refinement remain open.
* `cnf_semantics` and `sat_excludes_both` transport [Lean4Lean's reduction](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/LevelSat.v#L498-L503).
  Every satisfiable CNF yields a level pair for which **neither**
  implementation may return positive, for any LeanPort fuel. The proof
  includes a concrete one-clause example. Timeouts, negative answers and
  incomplete searches cannot certify satisfiability. Unsatisfiability
  alone cannot force the two algorithms to answer positively.

This identifies a useful test strategy. Generate formulas together
with explicit satisfying assignments and test that no positive result
is possible. Separately test the two verdicts of the equal pair above.
For semantic regression tests, retain distinct outcomes for declined
or exhausted requests. Preserve the exact pinned verdict in all
implementation correspondence obligations.

## Evidence and replay

The [first build](run-1.log) failed on a list lemma argument in the
[first source](attempt-1.v.txt). A [fresh replay](run-2.log) used no
previous proof objects. The [result](result.json) records all 14
project libraries, with both Syntax modules kept distinct, 16 successful
supervised commands and four empty kernel categories. The [offline
review](review.log) checks both complete [command archives](archives.sha256),
including the eight exact queries, their closed answers, object hash
chains through the recursive check, tool identities and resource samples.
It reads records only. Compiler objects remain outside the archives.

The [manifest](../../lean4lean/pins.json) gives Git blob IDs and SHA-256
hashes for all 13 imported project files. The LeanPort blobs were matched
to the recursive GitHub tree at the linked revision, the ConLeche blobs
to git ls-tree. For a fresh replay use the Linux toolchain pinned by
[the driver](../../lean4lean/check.py) and a checkout of Lean4Lean at
the linked revision. Pass the root of that checkout and an absent build
directory outside both repositories. Run serially from this repository
with the same Python and shared proof lock.

```bash
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
"$py" -B verification/cloud/evidence/lean4lean-universes-v1/review.py
"$py" -B verification/cloud/lean4lean/check.py "$LEAN4LEAN_ROOT" "$NEW_BUILD"
```

The experiment covers numbered, metavariable-free universe syntax only.
It gives no whole-checker, file, HOL Light or actual x64 acceptance.
The [Lean4Lean stream theorem](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/VerifyCachedChecker.v#L6412-L6418)
still requires empty-environment injectivity, eligible requests and
acceptance. The model and executable correspondence obligations here
remain independent. `proof_acceptance=false`, `full_port_complete=false`.
