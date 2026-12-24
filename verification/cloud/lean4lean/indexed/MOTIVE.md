# When raw comparison follows the written index

**The forecast below is now proved for every fuel.** See
[the checker equations and admission bridge](MOTIVE-CHECK.md).
The original experiment follows unchanged.

---

**Finite executable experiment.** [MotiveProbe.v.in](MotiveProbe.v.in)
changes the [Church example](GATE-CHECK.md). Use the same certified
seven-action environment, index with delay k and major with delay j.
The motive now maps i and t to B(i) → B(i). The two minors are
identities annotated at their respective fibres. The point of the
test is to make the written index visible in the type of the result.

## Smallest mismatch tested

Let the index choose left, the major choose right and both delays be
zero. Public `whnf` returned the right identity at fuel three. The
first answer from raw `defeq` against the right identity was
`Accept false` at fuel ten. Against the **left** identity it returned
`Accept true` at fuel ten. Inference, checking against either header,
checked equality and theorem admission all rejected the source with
`TypeMismatch` from their first decisive fuel, nine.

The mismatched call is ill-typed according to the executable test.
Raw conversion assumes typed operands. This example gives no
counterexample to type preservation or to conversion on well-typed
terms. A likely explanation is that inference for the proof shortcut
keeps the written index and skips checking the major. The
constant-motive theorem does not prove the new behavior.

## A candidate formula

Set T = max(9, 5 + k). Write c for the written choice, b for the
major's answer and d for the reference fibre. Each table entry
predicts the first response other than `Decline OutOfFuel`.

| Method | Condition | Fuel | Response |
|---|---|---:|---|
| `whnf` | All | 3 + j | Identity at b |
| `infer` | c = b | T | Accept |
| `infer` | c differs from b | T | Type mismatch |
| `defeq` with identity at d | All | T + 1 | Boolean c = d |
| `check` or `admit` at header d | All | T | Accept iff c = b = d, otherwise type mismatch |
| `check_defeq` with identity at d | c = b = d | T + 1 | Accept |
| `check_defeq` with identity at d | Otherwise | T | Type mismatch |

The test used all eight triples of Boolean choices, k from 0 to 14,
and j in {0, 14}. Each search began at zero, stopping at the first
decisive response or after fuel 31. The 240 cases gave zero deviations.
It tests the weak-head syntax by `expr_eqb`. For inference it tests the
status without comparing the returned type expression. It does not
check persistence of answers above their first thresholds.

## Reproduction

Use a [gates replay tree](REPLAY.md) and a fresh directory outside
the checked trees. From `verification/cloud/lean4lean` run

```sh
cp indexed/MotiveProbe.v.in "$SCRATCH/MotiveProbe.v"
rocq compile -q -Q "$GATES/LeanPort" LeanPort -Q "$GATES/Joint" Joint \
  "$SCRATCH/MotiveProbe.v" > "$SCRATCH/motive.log"
sha256sum "$SCRATCH/motive.log"
```

Both toolchain extractions with their corresponding gates trees
returned the same output hash
`98b3f6c2939f722cd94968ccde4718cb66bdbbf9886d89e1f8a7de8ebfbf1514`.
The last two lists of deviations were empty. The preceding matrices
show k = j = 0 and k = 8, j = 14. The tens part gives the fuel and
the final digit the return code. Rows vary c, b, d in that order
with true first. Columns follow `probe` in the source. There is no
proof module or named assumption query for this experiment.

The next proof should first compute inference in unchecked mode on
the whole application. Then normalize only the resulting motive and
derive the proof comparison by the existing [fibre
test](SyncFilter.v). Check whether the one extra unit comes from
the comparison under proof irrelevance. Close the public declarations
with a typed extension theorem for each matching reference fibre.
