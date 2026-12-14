# Arithmetic parsing in HOL knot prerequisites

The original Linux attempt at commit `831b83287741bfde5a93879d63d9b6c79a2295d4`
retains the unmodified source files in Git and in its
[build archive](evidence/hol-linux-knot-65-111-v1/build.tar.gz).
Neither unit had been kernel accepted there.

The pinned HOL parser gives addition precedence 16 and subtraction 18.
See `arith.ml` lines 28–29, the ordering in `printer.ml` lines 85–91 and
expression parsing in `parser.ml` lines 337–347. HOL natural subtraction
truncates at zero. In the original row 72, `c+(d+k-1-i)` parses as
`c+(d+((k-1)-i))`. With d, k and i all 1 and c equal to 0 the guard
holds and the draft returns EBVar 1. Upstream returns bvar 0, and the
single-variable theorem requires EBVar 0.

The revised clause uses `c+((d+k)-1-i)`. This matches the pinned
[Lean definition](https://github.com/leanprover/con-leche/blob/e3fd221f1e43826653e210ff725fb2cc3e0d93f0/ConLeche/Kernel/ExprOps.lean#L686-L691)
and the grouping in [Rocq](../../rocq/CachedPrimitiveSyntax.v#L46-L47).
The kernel source SHA-256 is
`af64fc723d1438a24b906909b5679a9c6aec7cc8ef7c806d88586afc7f42e292`.
The pinned cached Lean reference and implementation agree at
`ConLeche/Cached/ExprOpsC.lean` lines 682 and 712.
Only the free-variable case of the recursive equation changes. All
exported theorem statements are unchanged. A matching proof subgoal
uses `(d+1)-1-d=0`.

Row 103 uses explicit parentheses around the sum in five tactic
quotations. The original `SUC d+j-d=SUC j` fails at d=1, j=0.
No definition or exported theorem statement changes in that file.

[Source selection](hol_knot_sources.py) records both hashes and checks
that undoing just the listed parentheses reproduces each original pin.
This is a repair of unverified source. Neither the source check nor the
counterexamples establish the positive theorems or full correspondence.
