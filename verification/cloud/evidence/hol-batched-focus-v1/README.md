# Focused HOL diagnostics for rows 128–133

The [selector](diagnose_batched.py) shares one prerequisite sequence
across four groups of related theorems. Each proof still has its own
original quotation and ordered dependency list. A failed proof blocks
its dependents. The remaining independent cases continue. No target
or prerequisite from this diagnostic advances the accepted registry.

The [six source tests](tests.log) cover nine selections, mutations and
the explicit union of targets. Four separate runs would execute 586
proof initializers and 2,410 event pairs. The combined case selects
40 distinct targets and requires 231 initializers and 687 pairs.
This saves three startup sequences. The counts measure the generated
workload. Timing requires an actual run. The per-command deadline and
memory contract are unchanged.

The files in this directory are snapshots. Use the original relative
layout under `/workspace/.proof-native` with the pinned dependencies.
From `verification/cloud` run the checks with

```sh
export PYTHONPATH="$PWD"
root=/workspace/.proof-native
python3 -B "$root/hol-speed-next/test_batched.py" -v
python3 -B "$root/hol-speed-next/diagnose_batched.py" --case all --trace --independent \
  --candidates "$root/hol-fast-after-127/equality-c" \
  --candidates "$root/hol-beyond-110/structural133/candidate"
```

Execution requires the separate `--execute` option. `full_port_complete=false`.

## Trial A

The [run](joint-a.log) used 191 prerequisite proofs and 40 targets.
Compilation passed. The [independent review](review-joint-a.json)
validated both receipts, 1,729 runtime inputs and 649 successful
events. `SOURCE_CACHED_LAMS_INNER_SIMULATION` failed at an existential
elimination. Five dependent targets were correctly blocked. The
runtime reached its wall time limit at 120.079 seconds in the
automated search for `SOURCE_CACHED_DELTA_BOTH_TRACE`.
No completion or registry credit.

The first packaging command used two unexpanded wildcard arguments
and reported them missing. The [partial file digest](incomplete-archive.sha256.txt)
describes that local copy, moved to `recovery/joint-a-partial.tar.gz`
under the native root. The [complete archive](trial-joint-a.tar.gz)
includes both candidate directories, command inputs, logs, original
receipts and source tests. It was compared with the build. Use only
its [sidecar](trial-joint-a.tar.gz.sha256) to verify the complete file.

## Trials B and C

[Trial B](joint-b.log) failed to compile. A closing parenthesis was
missing in the new proof of `SOURCE_CACHED_DELTA_BOTH_TRACE`. See the
[receipt review](review-joint-b.json). It checked 1,695 inputs.
[Trial C](joint-c.log) used the same candidates with this syntax fix.
Both the inner lambda simulation and the two-sided delta trace passed.
The outer lambda simulation failed with `CHOOSE` and blocked six
dependent proofs. The runtime reached the 120-second cap in the lazy
delta trace search. The [review](review-joint-c.json) checked the two
receipts, 1,730 runtime inputs and 655 successful events. Both trial
archives compared with their build trees. No registry credit.

## Trials D and E

[Trial D](joint-d.log) passed the outer lambda proof. The quick simulation
and lazy delta trace failed, blocking eight targets. It timed out on the
eta comparand frames. The [review](review-joint-d.json) matched 1,731
runtime inputs and 659 successful events.

[Trial E](joint-e.log) fixed both errors and used explicit frame lemmas
for eta. The runtime reached the end of the selection in 66.579 seconds
within the same 120-second bound. The [review](review-joint-e.json)
verified 1,732 runtime inputs, 674 successful events, six direct failures
and seven blocked dependents. Among the 40 targets, 27 passed this focused
diagnostic. The command exited nonzero. The direct failures remain in
the three delta simulations, eta simulation, structural frame and unit
simulation. No accepted registry changes.

Both archives compared with the builds. For the latest diagnostic,
restore the [trial](trial-joint-e.tar.gz) at the original native root and
use the following candidate arguments with the same selector and flags
as above.

```sh
  --candidates "$root/hol-joint-e" \
  --candidates "$root/hol-batch-delta-c" \
  --candidates "$root/hol-batch-loops-e" \
  --candidates "$root/hol-batch-eta-e" \
  --candidates "$root/hol-beyond-110/structural133/candidate"
```

## Trials F and G

[Trial F](joint-f.log) passed the delta, loop, eta and structural frame
repairs before timing out at the next structural simulation. Its
[review](review-joint-f.json) checked 682 successful events and no failed
or blocked proofs. The remaining five targets had no completed result.

[Trial G](joint-g.log) passed all 40 selected proofs and 191 prerequisite
proofs in one process. The [review](review-joint-g.json) checked both
commands, 1,732 runtime inputs and all 687 ordered events through
`B113_END`. The runtime took 64.790 seconds. Both trial archives were
compared with their builds. The [passing trial](trial-joint-g.tar.gz)
used these candidate paths with the same selection as Trial E.

```sh
  --candidates "$root/hol-joint-e" \
  --candidates "$root/hol-batch-delta-f" \
  --candidates "$root/hol-batch-loops-e" \
  --candidates "$root/hol-batch-eta-f" \
  --candidates "$root/hol-structural-g"
```

Full replay, dependency checks and registration are separate requirements.
`full_port_complete=false`.
