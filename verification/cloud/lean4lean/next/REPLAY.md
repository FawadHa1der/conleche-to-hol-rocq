# Replaying the selector, promotion and singleton proofs

Run from `verification/cloud/lean4lean`. The proofs use
[LeanPort at 5aaf5789](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79),
Rocq 9.3.1, Stdlib 9.2.0 and OCaml 5.5.2. The archived manifests
contain source hashes, object hashes, named assumption queries,
command arguments, exit codes, elapsed times, log digests and the
kernel summary. The corresponding compressed logs accompany each
manifest. No project objects are stored in these archives.

## Review without running Rocq

```sh
python3 -B next/series.py
```

This verifies the manifests pinned by [series.py](series.py), their
cumulative module, source, object and query inventories, archived
compiler logs and the recursive kernel logs. It also compares the
paired builds. With a local checkout of the pinned port, additionally run

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B admission/reproduce.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

The last two commands cover the earlier admission and dependent-observer
audits. The totals overlap. Reviewing an archive checks its integrity.
Only a new build executes proofs again.

## Recompile and replay recursively

Follow the [toolchain and admission instructions](../REPLAY.md)
through the admission build from source. Keep the same variables
`WORK` and `LEAN_ROOT`. Use a fresh destination.

```sh
python3 -B next/series.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/admission" "$WORK/arity"
```

The command checks the admission tree and historical records, copies
the verified admission inputs and 147 objects into an isolated
directory, then compiles 45 new modules in manifest order. It runs
`rocq check -o` with all project targets and checks the complete
recursive log. Finally it compares the new objects and compiler output
to the latest pinned build. Changing the prover build can affect the
object hashes even with the same reported version.

For an experiment, add the new file in this directory with one
`Print Assumptions` command per line and append its module name
after the pinned module list. Use a new build and a new evidence
directory. Leave previous proof files, drivers and manifests intact.
For example, after adding a module called `Candidate`, use

```bash
mapfile -t prior < <(python3 -c 'import json
print(*json.load(open("../evidence/lean4lean-arity-v1/result.json"))["modules"],sep="\n")')
python3 -B next/check.py build "$WORK/admission" "$WORK/candidate" \
  "${prior[@]}" Candidate --lean-root "$LEAN_ROOT"
python3 -B next/check.py review "$WORK/candidate" --lean-root "$LEAN_ROOT"
```

## Interpreting the counts

The records are cumulative along a single branch of the build.
The number of queries counts requested names, not distinct theorems
or nodes in a proof. The recursive library count includes dependencies.

| Record | Project libraries | Total | Named queries |
|---|---:|---:|---:|
| [Admission baseline](../../evidence/lean4lean-admission-v1/check.log) | 147 | 311 | 663 |
| [Rank two](../../evidence/lean4lean-ranktwo-v1/check.log) | 158 | 322 | 792 |
| [All finite cutoffs](../../evidence/lean4lean-sparse-v1/check.log) | 168 | 332 | 910 |
| [Symbolic levels](../../evidence/lean4lean-marked-v1/check.log) | 176 | 340 | 1,005 |
| [Numerical limit](../../evidence/lean4lean-promote-v1/check.log) | 185 | 349 | 1,095 |
| [Reopening](../../evidence/lean4lean-reopen-v1/check.log) | 189 | 353 | 1,145 |
| [Submitted recursor](../../evidence/lean4lean-arity-v1/check.log) | 192 | 356 | 1,157 |

The checks require predicative Set, no rewrite rules, no reported
axioms, no reliance on type-in-type, no unsafe fixpoints and no assumed
positivity. Rocq also lists three inductives in its category for indices
not mattering. These are `Corelib.Init.Datatypes.eq_true`,
`Stdlib.Logic.EqdepFacts.eq_dep` and `Corelib.Init.Logic.eq`.
The category is retained in the raw logs and summaries.

[The second numerical build](../../evidence/lean4lean-promote-reproduction-v1/)
and [the second arity build](../../evidence/lean4lean-arity-reproduction-v1/)
use the separately built admission objects and a second extraction
of the pinned toolchain. These are same-machine reproducibility
tests with the same kernel implementation. Object digests and
compiler output match. The two path-dependent recursive logs and
timings are retained separately.

## Independent finite experiments

Run the following with Node 24. They do not consume proof output.

```sh
node arrows/experiment.mjs
node safety/experiment.mjs
node next/experiment.mjs
```

The new test enumerates monotone maps on a two-token space using
discrete and chain orders for the inputs and outputs. Across 144
dependent product cases it tests 1,604 admissible function cases,
5,487 beta evaluations and 1,067 graph reconstructions for eta.
Two negative controls show how beta fails on an invalid argument
and how eta fails without relative upward closure. A separate
example checks the masked level difference at 65 assignments.
The corresponding general symbolic argument is in
[SortSpectrum.v](SortSpectrum.v). All JavaScript counts describe
finite experiments only.

`full_port_complete=false` and `proof_acceptance=false`.
