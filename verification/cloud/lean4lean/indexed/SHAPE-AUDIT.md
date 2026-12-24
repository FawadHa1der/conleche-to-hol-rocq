# When does the fuel answer stop helping?

**Update.** [Exact admission costs](GROUP.md) resolves the shorter
adaptive games through p = 23, including the exceptional six-bit
case. It proves a separate fixed-batch lower bound for p ≥ 24.

---


**Exactly 28 common turns suffice to make exhaustive search optimal
at every word length.** With 27 common turns two bits can be recovered
in two queries. With 28 they require three. This change comes from the
fuel used to compare the types of the minors, although every candidate
body is well typed.

## What the auditor can observe

Fix a known length n and padding p. The secret is a word w of n bits.
Append p zeros and form t = `code` of that padded word using the
[history encoding](SHAPE-HISTORY.md). Its height and number of forks
are n+p+3, its left depth is 1, and its right depth is 2. The body
is `gate t 0 true 0 true`. Start each trial at the **same** seven
declarations `ds` with the same fresh name. Charge one query for
the full result of LeanPort's `admit`, including the returned
environment on success.

A deterministic strategy may choose all of the following from past replies.

* An arbitrary finite arrow tree u and a bit d for the statement
  `A_u(d) → A_u(d)`. The chosen tree need not encode any word.
* A safe definition with any hints, a theorem, a safe opaque entry
  or an assumption. The assumption ignores the body.
* Any natural fuel, including values too low to finish checking.

[ShapeAudit.strategy](ShapeAudit.v) indexes a strategy by its number
of calls. A strategy with a smaller stopping time can discard unused
answers. [ShapePad.execute](ShapePad.v) supplies the actual trial
responses. The goal is to return w exactly for every word of length n.

This is a restricted observation model. Reading the body syntax or
the type annotations of its weak-head result would reveal the tree.
There is no bound here on observers with such access, on other header
languages, or on wall-clock timing.

## Why a test has only one possible exception

[The checking equations](SHAPE.md) give these thresholds.

    inference             I = max(9, n+p−18)
    successful admission  D = 12+n+p

Project u through the two outer forks if possible. Then read n bits
from the inner tree. Read 1 and go right when the left child is a leaf.
Otherwise read 0 and go left. At a missing fork keep reading zeros.
Call the word obtained `guess n u`. It decodes t exactly.

Let F be the cross-tree comparison cost in [ShapeCross](ShapeCross.v).
[ShapePadBound.deep](ShapePadBound.v) proves

    F(t,u) > 9+n  implies  guess n u = w.

A wrong turn either stops comparison immediately or charges a right
spine. Even if every remaining secret bit turns right, that spine ends
at the common zero padding or the last fork. A matched left leaf costs
eight. On the last turn, the proof needs only the bit itself. Requiring
a further lower bound on the remaining comparison would lose sharpness.

For any word other than the guess, the target comparison costs at most
n+10. From **p = 28** on, I covers that whole cost. The answer is
therefore independent of the secret for all but at most one word.
It is `Decline OutOfFuel` below max(I, header cost), then
`Reject TypeMismatch`. The separate header cost for a theorem depends
only on u. For an assumption the answer is always independent of w.

Follow the strategy once, supplying these ordinary responses at every
node. Record each guessed word and the final output. A word absent
from the list would follow this same path and fail. Hence m calls
must cover 2ⁿ words with at most m+1 entries. This argument does not
require the ordinary path to be realized by any secret.

Conversely, fix a default word. For each other word v try its own
padded header as an opaque entry with bit true and fuel D. By
[ShapePad.reveals](ShapePad.v), acceptance is equivalent to w = v.
Return the accepted label or the default. The same batch works for
every p, including the empty batch for n = 0.

[ShapePadGame.lower, upper and threshold](ShapePadGame.v) give the
matching **2ⁿ−1** cost for all p ≥ 28 and the least p for this uniform
statement. [ShapeAuditPath](ShapeAuditPath.v) and
[ShapeAudit](ShapeAudit.v) contain the earlier p = 30 proof.

## The two-bit counterexample

For any p ≤ 27, submit the opaque header for 11 with the same padding,
bit true and fuel 11. [ShapeTwo.signal](ShapeTwo.v) gives the full
reply for each possible secret.

| Hidden word | First reply | First bit |
|---|---|---:|
| 00 or 01 | `Reject TypeMismatch` | 0 |
| 10 or 11 | `Decline OutOfFuel` | 1 |

Next submit the header with the recovered first bit and second bit 1,
at fuel 14+p. Acceptance recovers the second bit. This is enough to
falsify the uniform lower bound for every shorter suffix. The theorem
leaves open the exact cost at larger n and small p.

## Independent test and direct controls

`node indexed/audit.mjs --check` searches finite decision trees by
partitioning the remaining secrets. It simulates fuel-limited product
traversal, using the known inference floor. It tries opaque requests
with both bits, all ordered trees through five forks, their outer
wrappers, the candidate trees and word trees through length n with
0 or 30 padding turns. Fuels range from I to D. There are 352,210
trials and 2,540,638 individual simulated outcomes including repetitions.

| n | p = 0, 24 or 25 | 26 | 27 | 28, 29 or 30 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 3 |
| 3 | 3 | 3 | 5 | 7 |
| 4 | 4 | 7 | 11 | 15 |

These are minima **within the sampled partitions**. For example the
p = 27 column suggests 3 · 2^(n−2) − 1 for n ≥ 2. An all-length
proof would have to rule out more informative probes outside the
sample. The script also generates 68 direct status comparisons using
only `admit`. They cover n = 2 and p in {0,27,28,30} and pass by
`vm_compute`. See the [replay guide](REPLAY.md) for the commands.
