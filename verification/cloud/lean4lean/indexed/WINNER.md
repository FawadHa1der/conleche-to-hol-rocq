# Hiding the input costs a factor proportional to arity

Consider one [declarative row](SHARED.md) u → v of arity U = d + 1.
A question evaluates one hidden level at one numerical valuation. A
deterministic strategy may use the complete transcript when choosing
the next side and valuation. There is no regularity, depth, list
length or coordinate height promise.

**The worst-case cost of detecting total collapse is Θ(U · 2^U)
with a hidden input, even if the output is public.** The same order
holds if both levels are hidden. With a public input and hidden
output it falls to [Θ(2^U)](SUPPORT.md). These asymptotic statements
follow by comparing the explicit finite inequalities below.

| Hidden | Lower bound | Upper bound |
|---|---:|---:|
| Output only | 2^d − 2 | 2 · 2^U |
| Input only | d · (2^(d−1) − 1) | 2^U + U · 2^(U−1) |
| Both | d · (2^(d−1) − 1) | 3 · 2^U + U · 2^(U−1) |

Use zero for the lower bound in trivial arities. The hidden-input
upper bound follows by [identifying u](IDENTIFY.md) and computing
the [support table](SupportJoint.v) of v locally. The [two-sided
strategy](WinnerGame.v) identifies u first and asks just two questions
per support of v. It also decides equality at any scoped selector
query. For the lower bound, `freeze` specializes every output call
of an arbitrary interleaved strategy to its public answer, padding
with a dummy input call. The one-sided theorem then applies.

## A single missing cut

Use d ≥ 1 slots and one extra signal t. Write s for the set of positive
slots, p for their maximum (zero if empty) and a = p + |s|. On these
valuations the reference input and the single public output are

    u = 0 if s is empty, otherwise a + 1
    v = max(d + 1, u, t if s is full else 0).

[WinnerWorld](WinnerWorld.v) proves the exact obstruction. At the
origin v crosses all cuts below d + 1. On the full support with unit
slots, u = d + 2 and the signal is unbounded. This crosses every cut
above d + 1 and supplies escape. At cut d + 1 the signal cannot help.
It is disabled away from full support and full support costs too much.
Hence rank d + 2 and total collapse both fail.

## One independent edit per winner

For each proper support w and every i in w, form a new input that
loses exactly one unit when s = w and slot i is the **unique maximum**.
Keep the original v fixed even when changing the input. Each expression
uses only the ordinary universe constructors.

* [WinnerPeak](WinnerPeak.v) measures the maximum after excluding i.
  Counting enabled slots with [bump](SupportWeight.v) preserves the
  strict gap precisely when i wins outright.
* [WinnerErase](WinnerErase.v) retains all masks except w, with the
  unraised price as a fallback. It takes the maximum with the bumped
  exclusion price plus one. The final imax against p restores zero on
  the empty support. `changed_iff` proves the exact distinguishing set.
* [WinnerFocus](WinnerFocus.v) puts d + 1 − |w| on i and one on each
  other enabled slot. The distinguished slot is at least two. At that
  point the edited input is at most d + 1 and v is at least d + 2.
  All other crossings survive because the edit only lowers u. The
  same high signal still gives escape.

Every edit changes both the rank d + 2 decision and total collapse.
Follow a strategy only on the reference input. If an edit never
changes an answer on this path, induction forces the same transcript
and final decision on the edited input. Each question on this path
can expose at most one edit. [WinnerCount](WinnerCount.v) counts
d · 2^(d−1) pairs over all supports and [WinnerLower](WinnerLower.v)
charges at most d of them to the omitted full support. For example
at U = 6 even an adaptive strategy needs at least 75 calls.

## Failed variants and finite tests

Without the outer imax, all candidates cost at least one at every
valuation and miss cut zero. Dropping the exclusion test lets a tie
expose multiple edits at once. For d = 3 the point (1,1,0) exposes
both winners of support {0,1} in that variant.

`node indexed/winner.mjs --check` separately tested 566,856 valuations
at d = 1 through 5. Exactly 196,112 exposed one edit and none exposed
two with the correction. All 114 designated witnesses passed. Finite
minimax games for d = 1,2,3 cost 0,2,9 respectively. The general
lower bound is the Rocq theorem, independent of these experiments.

The [refined construction](WINDOW.md) fixes the leading term for
a hidden input. The exact finite decision cost remains open.
The exact [identification cost](IDENTIFY.md) concerns a stronger
task. No result here derives executable admission of a collapsing row.
