# Reading shared recursor profiles through sort typing

Two fresh recursors suffice to detect **every** difference in the
[shared profile](SHARED.md) with a single fixed, constant-free judgment.
One fresh recursor can fail even when both original blocks contain
just one unary recursor.

The results apply to valid `SharedDecl.world J K rs` blocks. Each row
`u → v` gives the selector input and motive output of one recursor,
sharing arbitrarily many universe parameters. Write S(u) for equality
of the Church selectors at u, Prop for Sort 0 and ⊥ for Π X : Prop, X.

## A sharp bound on extensions

Fix the query **Sort x has type ⊥**, with one free universe parameter x
and no term variables. Compare two blocks using the same input and arity
maps J and K. Allow a common list of at most k fresh recursors, retaining
all original inputs, keeping K fixed and requiring validity on both sides.

[CutViewContext.two_exact](CutViewContext.v) proves that agreement of
this query in every such extension with k = 2 is equivalent to matching
all cut crossings and the escape bit. By `SharedContext.context_exact`
and [SharedCompare.compare_exact](SharedCompare.v), this also characterizes
agreement of all selector queries under arbitrarily many common additions
and can be decided by `compareb`.

* To read cut b, add `x → b` and `b+1 → x`. Together these cross every
  cut except b, and the latter escapes. Total collapse in the extension
  is equivalent to the old block crossing b. This includes b = 0.
* To read escape, add just `x → x+1`. This crosses every numerical cut
  and never escapes. Total collapse now reads the old escape bit.
* In both tests the fixed typing query observes total collapse by
  `Escape.bottom_sort_test`. Higher arities use only their first parameter.

[CutViewSharp.sharp](CutViewSharp.v) proves optimality for this query.
Take K identically zero so every recursor is unary. Compare the single
rows `1 → 1` and `1 → 2`. They differ on cut 1, but neither crosses zero
or escapes. With at most one common addition, collapse requires that
one row to cross zero and escape. A unary row with these properties
already crosses every cut. Indeed, for input u and output v, a gap
`u(x) + depth(v) < v(x)` requires x positive since `v(x) ≤ x + depth(v)`.
At a positive x, any unbounded unary input would be at least x. So u
is constant, hence zero by crossing zero. The output must be unbounded
since a constant would be at most its depth. Thus the same addition
collapses both original blocks or neither. The lower bound concerns this
fixed observation and the indicated extension class.

## Exact judgments before adding anything

For well-scoped levels in any well-formed term context, define R(u,v)
to hold if the world collapses, the levels agree on all assignments,
or S(n) holds for some numeral n with both u+2 and v+2 at most n
on every assignment. This agrees with `CutViewSort.related` since S(0)
always holds.

| Observation | Necessary and sufficient |
|---|---|
| Cast path from Sort u to Sort v | R(u,v) |
| Sort u has type Sort v | R(u+1,v) |
| Sort u and Sort v definitionally equal at some common type | R(u+1,v+1) |
| Sort u and Sort v definitionally equal at a specified T | Both have type T |
| Cast path from Sort u to some product | S(u+2) |
| Sort u equals Π _ : Sort u, Sort u at Sort (u+1) | S(u+2) |
| Sort u has type Prop | S(u+3) |
| Sort u has type ⊥ | S(u+3) |
| Sorted head disjointness | S(2) fails |
| Sorted sort injectivity | S(4) fails |

[CutView](CutView.v) validates the marked hierarchies simultaneously for
all rows at any missed cut, and the eventual hierarchy whenever escape
fails. [CutViewSort](CutViewSort.v) splits into a first missed cut, all
numerical selectors without escape, and total collapse. In the middle
case all constant levels can be joined, while distinct unbounded levels
remain separated. A common type yields a path joining the two successors,
which suffices to derive equality at that type.

[CutViewHead](CutViewHead.v) uses two graph tokens. A product contains
neither the bare atom nor its type token. At cut n the marked sort
at value i contains one of them whenever i + 2 exceeds n. This forces
the same bound for a path to **any** product, even through intermediate
types of unknown shape. Conversely rank erasure gives equality to the
specific nondependent product in the table. Applying the path bound to
the successor sort explains the extra step for typing at ⊥. The S tests
use [SharedSpectrum.exact_test](SharedSpectrum.v) or the certificates in
[AffineCertificate](AffineCertificate.v).

## Scope and continuation

The five Rocq modules have 40 proof assumption probes. The results concern
LeanPort declarative judgments. They give no executable admission trace
for these recursors. An open step is to test cancellation of two arbitrary
product heads when S(1) fails. The token argument above separates a sort
from a product but gives no reconstruction of a dependent codomain.

`full_port_complete=false` and `proof_acceptance=false`.
