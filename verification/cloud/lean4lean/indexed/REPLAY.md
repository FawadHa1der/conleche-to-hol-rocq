# Checking the indexed results

Run from `verification/cloud/lean4lean` with the LeanPort source at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. The builds here used
Rocq 9.3.1 and OCaml 5.5.2. The two toolchain extractions and two
arity trees ran on the same host and used the same kernel implementation.

## Review the archived evidence

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/rank_pair.py --lean-root "$LEAN_ROOT"
python3 -B indexed/zero_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

The first command verifies all ten pinned records below, their parent
records, source inventories and compressed logs. It checks all five pairs
and the unchanged prefixes of the later builds. Use `indexed/pair.py`
for the first pair alone, `indexed/limit_pair.py` for two pairs,
`indexed/composition_pair.py` for three pairs and
`indexed/independent_pair.py` for four pairs. Omit `--lean-root` and
`--git` for offline checks without the external checkout. Review does not invoke
the kernel. The other commands cover the earlier research series.

| Record | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Arity baseline](../../evidence/lean4lean-arity-v1/check.log) | 192 | 356 | 1,157 |
| [Indexed](../../evidence/lean4lean-indexed-v1/check.log) and [second build](../../evidence/lean4lean-indexed-reproduction-v1/check.log) | 225 | 389 | 1,448 |
| [Shared universe](../../evidence/lean4lean-limit-v1/check.log) and [second build](../../evidence/lean4lean-limit-reproduction-v1/check.log) | 242 | 406 | 1,589 |
| [Composition and machine](../../evidence/lean4lean-composition-v1/check.log) and [second build](../../evidence/lean4lean-composition-reproduction-v1/check.log) | 265 | 429 | 1,885 |
| [Independent universes and executable fragments](../../evidence/lean4lean-independent-v1/check.log) and [second build](../../evidence/lean4lean-independent-reproduction-v1/check.log) | 298 | 465 | 2,250 |
| [Shared ranks, CNF, reader and admission](../../evidence/lean4lean-rank-v1/check.log) and [second build](../../evidence/lean4lean-rank-reproduction-v1/check.log) | 333 | 500 | 2,595 |

The separate [zero comparison](../../evidence/lean4lean-zero-v1/check.log)
and [second build](../../evidence/lean4lean-zero-reproduction-v1/check.log)
each contain 193 project libraries, 357 with dependencies and 1,176
queries. The second command verifies this pair. It branches directly
from the same arity parents. Its sole additional project module is
[ZeroFuel](ZeroFuel.v), with 19 queries. Counting the common baseline
once gives 334 distinct project libraries and 2,614 queries across
the rank and zero pairs. These are overlapping replays.

The table gives cumulative counts. The independent universes pair added 33
project libraries, `Stdlib.Sorting.Permutation`, `Stdlib.Lists.ListDec`
and `Stdlib.Lists.Finite`. Each pair compares all project object
digests and compiler output. Invocation times, the parent manifest
and path-dependent kernel logs are recorded separately.
The 141 modules above arity contribute 1,438 named `Print Assumptions`
queries, including 345 in the last 35 modules.
Each compilation log must consist exactly of the expected number
of closed-context answers. The counts refer to assumption queries. A query can name a definition.

| Addition since the independent universes pair | New modules | New named queries |
|---|---:|---:|
| [Shared levels, spectra and optimal bounds](SHARED.md) | 13 | 110 |
| [Boolean satisfiability reduction](CNF.md) | 2 | 29 |
| [Readable beta paths and empty tests](ReadSubEmpty.v) | 5 | 24 |
| [Mixed admission, typing and alias chains](BodyStream.v) | 9 | 50 |
| [Projection programs, comparison and diagonal](DiscardDiagonal.v) | 6 | 132 |

| Addition since the composition pair | New modules | New named queries |
|---|---:|---:|
| [Independent recursor arities](INDEPENDENT.md) | 11 | 101 |
| [Declaration histories](PrefixMatchStream.v) | 9 | 66 |
| [Identity applications](TreeCheckProgram.v) | 3 | 127 |
| [Open calls at arbitrary levels](CrossRead.v) | 10 | 71 |

## Rebuild and check recursively

First produce the arity tree following the [previous replay guide](../next/REPLAY.md).
Keep its `WORK` and `LEAN_ROOT`. Use an unused destination.

```sh
python3 -B indexed/rank_pair.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/arity" "$WORK/rank"
python3 -B indexed/check.py review "$WORK/rank" --lean-root "$LEAN_ROOT"
python3 -B indexed/zero_pair.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/arity" "$WORK/zero"
python3 -B indexed/check.py review "$WORK/zero" --lean-root "$LEAN_ROOT"
```

[check.py](check.py) verifies the earlier tree, copies the 192 pinned
sources and objects, and recompiles all 141 indexed modules in manifest
order. It then invokes `rocq check -o` on all 333 project libraries
with their recursive dependencies. The second command also verifies
the local files against the resulting hashes. The paired driver
compares the result with the archived reference.

The summaries preserve predicative Set, no rewrite rules, no reported
axioms, no reliance on type-in-type, no unsafe fixpoints and no assumed
positivity. Rocq lists `Corelib.Init.Datatypes.eq_true`,
`Stdlib.Logic.EqdepFacts.eq_dep` and `Corelib.Init.Logic.eq` in the
category for indices not mattering. These entries remain in the logs.
The checks concern the indicated research judgments. Both project
acceptance flags stay false.

## Independent runs

```sh
node arrows/experiment.mjs --check
node next/experiment.mjs --check
node indexed/experiment.mjs --check
node indexed/orbit.mjs --check
node indexed/context.mjs --check
node indexed/independent.mjs --check
node indexed/shared.mjs --check
node indexed/cnf.mjs --check
```

Node 24.22.3 was used. Omit `--check` for details. These experiments
are separate from the Rocq proofs and do not generate their inputs.

Run the four finite public-checker tests in a new directory outside
the reviewed tree. The open trial reports `(556, 0)` and `(411, 0)` for
one and two parameters. The projection trial checks 512 ordered
comparisons and the divergent control, with two closed answers.
The binder trial reports `(480, [])` and `(240, [])`, followed by a
closed answer for the concrete alias example. The deep trial reports
`(240, [])` and two closed answers. These VM computations
are separate from the archived proof replay.

```sh
TRIAL=$(mktemp -d)
cp indexed/tests/*.v "$TRIAL/"
cp -r "$WORK/rank/LeanPort" "$WORK/rank/Joint" "$TRIAL/"
cp "$WORK/zero/Joint/ZeroFuel.vo" "$TRIAL/Joint/"
(
  set -e
  cd "$TRIAL"
  for test in OpenTrial DiscardTrial BodyTrial DeepTrial; do
    rocq compile -Q LeanPort LeanPort -Q Joint Joint "$test.v"
  done
  rocq check -o -Q LeanPort LeanPort -Q Joint Joint \
    OpenTrial DiscardTrial BodyTrial DeepTrial
)
```

This additional recursive check passed over 409 libraries on the
combined trial copy, with no reported axioms, unsafe fixpoints,
assumed positivity or reliance on type-in-type. It checks definitions
and finite example proofs. The displayed `Eval vm_compute` results
come from compilation. This extra check has no pinned manifest and
its library count overlaps the two paired builds.

## Audit recovery

Two preliminary builds through the 139th indexed module completed
recursive checking, but the archive validator rejected the name
`Joint.Discard.term`. Rocq reports the declaration as an inductive.
The frozen verifier matches named queries against constants. The
new proof source now queries the generated elimination principle
`Joint.Discard.term_ind`. The kernel still checks the inductive and its
positivity. Two additional builds started with the old query were
stopped before completion. No preliminary build is an archived pass.

The paired rank replay used fresh directories and the original verifier
and included both CNF modules. A future assumption query should name
a constant present in the kernel log. Keep the historical validators
and evidence intact.

## Add a proof without altering the earlier evidence

Place a new module in this directory, with one named
`Print Assumptions` per line. In Bash, for `Candidate.v`, run

```bash
mapfile -t prior < <(python3 -c 'import json
print(*json.load(open("../evidence/lean4lean-rank-v1/result.json"))["modules"],sep="\n")')
python3 -B indexed/check.py build "$WORK/arity" "$WORK/candidate" \
  "${prior[@]}" ZeroFuel Candidate --lean-root "$LEAN_ROOT"
python3 -B indexed/check.py review "$WORK/candidate" --lean-root "$LEAN_ROOT"
```

Preserve the evidence directory under a new name. Do not replace
historical records or commit the compiled objects.
