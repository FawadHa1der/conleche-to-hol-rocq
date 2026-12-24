# Which paths matter in a dependent arrow tree?

**Update.** The [all-fuel theorem](SHAPE.md) corrects the inference
forecast below. The [first counterexample](SHAPE-ALPHA.md) has 31
forks. The original finite observations and prediction follow.

---

**Experimental forecast.** The [single-leaf proof](MOTIVE-CHECK.md)
has no shape parameter. [ShapeProbe](ShapeProbe.v.in) replaces its
fibre B(i) by the interpretation A(i) of an arbitrary binary tree,
using B(i) at every leaf and a function type at every fork. The
motive returns A(i) → A(i). The minors are still the identities at
the two constructor fibres. A right turn enters a binder. The
generator increments the de Bruijn index of i at that turn only.

## A failure of the first prediction

Let all selectors choose left and take zero delays. With a tree of
twelve right turns (one leaf to the left of each fork) the first
leaf is only one step away. A comparison against the opposite
identity might seem to require just one extra unit of fuel. The
observed extra cost is **six** units for raw comparison. A formula
depending only on the first leaf also misses the inference cost.

| Operation | Compare to the selected identity | Compare to the opposite identity |
|---|---:|---:|
| Public weak-head evaluation | 3 | 3 |
| Inference | 17 | 17 |
| Raw comparison | 22, true | 16, false |
| Checking at the header | 21, accept | 17, reject |
| Checked equality | 22, accept | 17, reject |
| Theorem admission | 21, accept | 17, reject |

## Three depths

Count edges to the leftmost leaf L, to the rightmost leaf R, and
to a deepest leaf H. As before c is the written choice, b the major
and d the requested identity. Their delays are k for c and j for b.
The tentative formula for first decisive fuel is

    T = max(9, 5+k)
    I = max(T, 5+R)
    C = T + (H if c=d else L)
    F = 1 + max(C, 3+R)
    P = max(I,C) if c=b else I

* Evaluation returns the identity at b at 3+j.
* Inference costs I and accepts exactly when c=b.
* Raw comparison costs F and returns the Boolean c=d.
* Type checking and theorem admission cost P. They accept exactly
  when c=b=d. Checked equality has the same condition, costing
  max(P,F) on success and P on failure.

The first two parameters L and H suggest a left-to-right traversal
of products with short-circuiting at a mismatched domain. The right
edge count R has a different potential explanation. The universe of
a product is an imax. The [normalization recurrence](COMPARISON.md)
for an imax with a tree of zero leaves on the right charges one
plus that tree's right depth, irrespective of the left argument.
The sort of the statement A(i) → A(i) should therefore carry a
cost of 1+R. A proof still needs to follow the checker's actual
sort computation, the proof shortcut and the tests of both minors.

## Reproduction and scope

Use a fresh scratch directory and the built [motive tree](REPLAY.md).

```sh
cp indexed/ShapeProbe.v.in "$SCRATCH/ShapeProbe.v"
rocq compile -q -Q "$WORK/motive/LeanPort" LeanPort \
  -Q "$WORK/motive/Joint" Joint "$SCRATCH/ShapeProbe.v"
```

The probe uses `vm_compute` on the six public interfaces, seeking
the first answer other than `Decline OutOfFuel` from fuel 0 through
39. The encoded answer is ten times that fuel plus a status digit.
The codes 1, 2 and 6 mean success, type mismatch and raw false.
Evaluation additionally checks the exact returned arm. Inference
and admission check status only.

The five batches cover all ordered trees through five forks at
(k,j) = (0,0) and (8,14), three families of combs, and three
larger instances. With eight Boolean triples per matrix, the
1,304 rows include repetitions. All five comparisons returned true.
Both Rocq installations produced byte-identical output. The final
two probes print the
two columns of the table in reverse order. An exploratory run on
a right spine of depth 24 was stopped after it grew to about
2.8 GiB resident. No conclusion is drawn for that case.

These are finite observations, outside the recursive archive counts.
They cannot establish persistence above threshold, declarative
typing, or a general theorem about arbitrary trees or programs.
