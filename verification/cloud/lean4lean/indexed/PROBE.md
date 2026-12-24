# How much can one recursor reveal?

Fix the declarative query **Sort x has type ⊥** at one free universe
parameter and no local variables. This observes total collapse. Compare
two valid shared blocks with the same input map J and arity map K. Keep
both original blocks' inputs and allow up to k common fresh rows, subject
to validity on both sides. Recursor c has K(c) + 1 level parameters.

A row u → v crosses cut b when some assignment has u ≤ b < v. It escapes
when some assignment has u + depth(v) < v. A block crosses or escapes if
any row does. A profile records all crossings and the escape bit.
The initial segment records which k have **all** cuts below k crossed.
Thus it records the first missed cut, with a separate case for no miss.

## Exact equivalence for the fixed query

| Allowed additions | Necessary and sufficient for agreement |
|---|---|
| None | Same collapse bit |
| One, some common fresh name has at least two parameters | Same profile |
| One, only unary names available, both bases escape | Same profile |
| One, only unary names available, neither base escapes | Same initial segment |
| One, just one base escapes | Always distinguishable |
| Two or more | Same profile |

[ProbeUnary.characterization](ProbeUnary.v) states the one-addition result
constructively for an arbitrary K. Both escape and the initial segment
must agree. If a fresh name of higher arity exists or the left block
escapes, the profiles must agree. This formulation requires no decision
procedure for the existence of a suitable name. See [CutView](CUTVIEW.md)
for the two-addition theorem and other observable judgments.

## The separating rows

* The unary row x → x+1 crosses every cut without escaping. It makes the
  query read the old escape bit.
* The unary row k → x escapes and crosses just the suffix starting at k.
  It reads membership of k in the initial segment.
* To isolate one cut b with two parameters, take
  `imax (b+1) y → max b (imax x y)`. When y is zero the pair is (0,b).
  Otherwise the input is at least b+1. Setting y to one and varying x
  crosses every higher cut and gives escape. Thus only crossing b is
  left for the old block.
* When the old block already escapes, one parameter suffices for the
  same cut test. Take `imax (b+1) x → max b (imax (x+1) x)`.
  The second guard matters at b = 0. The unguarded successor would
  cross zero when x = 0.

[ProbeOne](ProbeOne.v) proves these separations using level syntax,
validity of each extension, and the collapse criterion. The converse
for unary extensions needs a rigidity fact. If a unary row escapes,
the witnessing x is positive since v(x) ≤ x + depth(v). An unbounded
unary input would be at least x there. So the input is constant, and
a constant output would violate the gap bound. The unbounded output
therefore crosses precisely a suffix. If neither base escapes, a
successful test must use such a row. Crossings beyond the first miss
carry no extra information in that case.

## Decision and its limit

[ProbeDecide.correct](ProbeDecide.v) decides agreement at every budget.
At budget one it takes an extra Boolean saying whether a spare name
of arity at least two exists. The proof discharges that input for
uniformly unary K. Matching initial segments requires testing only
through one plus the larger output depth. Full profiles use the
[existing comparison](SharedCompare.v), whose bound also uses inputs.
At budgets zero and at least two the Boolean is ignored.

That one bit has a real cost for arbitrary functions K. Fix the original
rows 1 → 1 and 1 → 2. They disagree at cut 1 and both miss zero.
[ProbeOracle.sensitive](ProbeOracle.v) proves agreement with up to one
addition **iff no spare name exists**. For any finite set of inspected
names, `no_finite_support` puts a single binary name elsewhere in a
unary map and flips the answer. In particular a Boolean algorithm whose
answer at the all-unary map is fixed by finitely many point queries
cannot be correct on all maps.

Theorem `sequence` encodes an arbitrary Boolean sequence into the arities
of a disjoint family of numerical names. Agreement on that fixed pair
is equivalent to every sequence entry being false. Deciding agreement
uniformly would therefore give weak limited omniscience. This is a
reduction. No omniscience principle is assumed. Finite representations
of K that expose spare arity remain usable.

## Independent finite experiment

Run `node indexed/probes.mjs --check` from the parent directory.
The program computes finite transfer tables and iterates closure.
It tests all 256 crossing masks on cuts 0–7 with three tails beginning
at 8, for 768 profiles and 295,296 unordered comparisons including self
pairs. It also checks alternative row implementations, with 603 distinct
changes of transfer table. The sampled unary grammar gives 91,204 rows,
augmented by the directed tests above. The binary grammar gives 576
rows plus directed tests.

One unary addition leaves 266 classes and 43,435 pairs of different
profiles unresolved. Two unary additions or one binary addition separate
all 768. Controls identify the parameters and drop the output guards.
These are bounded JavaScript experiments. The four Rocq files above
contain 32 named assumption queries and quantify over arbitrary valid
blocks. No construction here proves executable admission for a
collapsing block.

`full_port_complete=false` and `proof_acceptance=false`.
