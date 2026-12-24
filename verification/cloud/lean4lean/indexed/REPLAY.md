# Checking the indexed results

Run from `verification/cloud/lean4lean` with the LeanPort source at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. The builds here used
Rocq 9.3.1 and OCaml 5.5.2. The two toolchain extractions and two
arity trees ran on the same host and used the same kernel implementation.

## Review the archived evidence

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/composition_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

The first command verifies all six pinned records below, their parent
records, source inventories and compressed logs. It checks all three pairs
and the unchanged prefixes of the later builds. Use `indexed/pair.py`
for the first pair alone and `indexed/limit_pair.py` for the first two pairs.
Omit `--lean-root` and `--git` for offline
archive checks without the external checkout. Review does not invoke
the kernel. The other commands cover the earlier research series.

| Record | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Arity baseline](../../evidence/lean4lean-arity-v1/check.log) | 192 | 356 | 1,157 |
| [Indexed](../../evidence/lean4lean-indexed-v1/check.log) and [second build](../../evidence/lean4lean-indexed-reproduction-v1/check.log) | 225 | 389 | 1,448 |
| [Shared universe](../../evidence/lean4lean-limit-v1/check.log) and [second build](../../evidence/lean4lean-limit-reproduction-v1/check.log) | 242 | 406 | 1,589 |
| [Composition and machine](../../evidence/lean4lean-composition-v1/check.log) and [second build](../../evidence/lean4lean-composition-reproduction-v1/check.log) | 265 | 429 | 1,885 |

These are cumulative counts. Each pair compares all project object
digests and compiler output. Invocation times, the parent manifest
and path-dependent kernel logs are recorded separately.
The 73 modules above arity contribute 728 named `Print Assumptions`
queries, including 296 in the last 23 modules.
Each compilation log must consist exactly of the expected number
of closed-context answers. A named query count is not a theorem count.

## Rebuild and check recursively

First produce the arity tree following the [previous replay guide](../next/REPLAY.md).
Keep its `WORK` and `LEAN_ROOT`. Use an unused destination.

```sh
python3 -B indexed/composition_pair.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/arity" "$WORK/composition"
python3 -B indexed/check.py review "$WORK/composition" --lean-root "$LEAN_ROOT"
```

[check.py](check.py) verifies the earlier tree, copies the 192 pinned
sources and objects, and recompiles all 73 indexed modules in manifest
order. It then invokes `rocq check -o` on all 265 project libraries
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
```

Node 24.22.3 was used. Omit `--check` for details. These experiments
are separate from the Rocq proofs and do not generate their inputs.

## Add a proof without altering the earlier evidence

Place a new module in this directory, with one named
`Print Assumptions` per line. In Bash, for `Candidate.v`, run

```bash
mapfile -t prior < <(python3 -c 'import json
print(*json.load(open("../evidence/lean4lean-composition-v1/result.json"))["modules"],sep="\n")')
python3 -B indexed/check.py build "$WORK/arity" "$WORK/candidate" \
  "${prior[@]}" Candidate --lean-root "$LEAN_ROOT"
python3 -B indexed/check.py review "$WORK/candidate" --lean-root "$LEAN_ROOT"
```

Preserve the evidence directory under a new name. Do not replace
historical records or commit the compiled objects.
