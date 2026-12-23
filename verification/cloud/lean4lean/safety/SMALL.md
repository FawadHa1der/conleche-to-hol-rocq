# The first five diverging programs

One node is a variable occurrence, an abstraction or an application.
A variable index costs one node regardless of its value. Count de Bruijn
trees, so renaming a bound variable gives no extra program. Evaluation
stops at a lambda, even if the body diverges.

With these conventions there are **41,272** closed source terms with at
most eleven nodes. All but five reach weak-head normal form in at most
four steps. The following counts are evaluations of checked definitions
in [Census.v](Census.v). The evaluator and enumeration have separate
correctness proofs.

| Weak-head contractions | Closed terms |
|---:|---:|
| 0 | 38,438 |
| 1 | 2,163 |
| 2 | 494 |
| 3 | 160 |
| 4 | 12 |
| No finite result | 5 |

Write D = λx. x x, R = λx. x (x x), and L = λx. (x x) x. The complete
exception list is **D D, D R, D L, R D, L D**. The JavaScript experiment
saw repeated states for three. Its fuel or size limits left D R and D L
inconclusive. A proof accounts for all five, including the growing runs.

## Why the exceptions never stop

Take an application tree of at least two leaves, where each leaf is a
lambda whose body consists of at least two copies of its variable combined
by application, with any bracketing. At a root redex substitution replaces
each copy by an entire tree. The result still has at least two leaves.
A contraction inside a subtree preserves that shape too, and each such
tree has a weak-head step. [Duplicators.v](Duplicators.v) proves these
facts for all sizes. The executable test is `perpetual`.

[Enumerate.v](Enumerate.v) proves exact coverage and absence of duplicates
at each size. [Small.v](Small.v) combines sizes, verifies the deterministic
step function against `wh_step`, and checks that each input passes either
the duplicator test or a four-step evaluator. The evaluator alone never
reports divergence. The kernel checks `checked_range` and `exception_list`.
The theorem `ticks_exact` relates the successful results to the same
step counts used in [the cost equations](README.md#exact-costs-and-independent-experiment).
The ten-node example in `sharp_four` attains four steps.

## The exact limit of the test

At twelve nodes there is already an exception outside the grammar.
Let W = λx. D x. Then D W → W W → D W. The W body contains a nested
lambda, and neither state passes the test. [Census.v](Census.v) proves
the two-cycle stays outside the grammar under weak-head reduction and
that twelve is the least possible size for a missed diverging term.

[FiniteSafety.v](FiniteSafety.v) transports the classification to the
rank-one theory. Among these 41,272 **source indices**, exactly the five
exceptions yield a C(t) preserving each proposition under every finite
run in the specified range of relations. The other 41,267 yield a
reachable untypable term. These counts are indexed by source syntax.
The declarative theory equates all the corresponding proofs at B.

## Replay

Follow [the build instructions](README.md#reproduce-the-proofs) through
the preservation replay. Then run in this directory with a fresh output
path and Rocq 9.3.1.

```sh
python3 -B check.py /path/to/preservation-build /path/to/new-build \
  Stuck Observe Guard Halting Compatible Strategy Scott DiagonalSafety Cost CompatibleCost \
  Enumerate Duplicators Small Census FiniteSafety --lean-root /path/to/leanport
python3 -B review.py ../../evidence/lean4lean-census-v1 --lean-root /path/to/leanport
```

The [archive](../../evidence/lean4lean-census-v1/) includes the earlier
safety results. The combined run covered 140 project libraries, 304
including dependencies, with 630 named queries closed. Counts from
overlapping checks must not be added. The recorded context summary
has the same three standard entries in the indices category as the
[safety run](README.md#reproduce-the-proofs).
`full_port_complete=false` and `proof_acceptance=false`.
