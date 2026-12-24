# Exact admission costs below the exhaustive threshold

Adaptive admission queries recover six hidden bits in **7 calls**
with 23 common turns, **11** with 24, and **63** with 28. The
secret has 64 possibilities in each case. The decisive distinction
is whether the fuel ran out before LeanPort could reject a trial.

## Observation model and costs

Use [the admission game](SHAPE-AUDIT.md). Each trial begins in the
same certified seven-declaration world at the same fresh name.
The hidden body uses the tree for an n-bit word followed by p zero
turns. The deterministic observer chooses a header tree and bit,
style and natural fuel. It sees the entire public `admit` reply,
including the environment on success. Headers can be arbitrary
trees, even outside the encoding. The style can be an assumption,
theorem, safe definition with any hints or safe opaque entry.
The observer has no direct access to the syntax or elapsed time.

For p ≥ 24 and n > 0 define r = min(4,n−1,max(0,28−p)) and
k = n−1−r. The exact worst-case costs in calls are

| Observer | Cost | Theorem |
|---|---:|---|
| Adaptive | (r+2) · 2^k − 1 | [GroupOptimum.optimal](GroupOptimum.v) |
| Fixed batch | 2^n − 1 | [GroupBatch.fixed](GroupBatch.v) |

Length zero always costs zero. In particular the conjecture for
p = 27 holds at every n ≥ 2, with cost 3 · 2^(n−2) − 1.

For **p = 23** the adaptive cost is n through length five, seven
at length six, and 6 · 2^(n−6) − 1 at every n ≥ 7. At **p ≤ 22**
the same results hold through length six, and the formula for
longer words is an upper bound. See [the shorter games](#the-shorter-games)
for the known lower bound. The optimal fixed batch at p < 24
remains open in general.

| n | p = 23 | 24 | 25 | 26 | 27 | ≥ 28 |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 5 | 5 | 9 | 15 | 23 | 31 |
| 6 | 7 | 11 | 19 | 31 | 47 | 63 |
| 7 | 11 | 23 | 39 | 63 | 95 | 127 |

## Why arbitrary trials cannot do better

[GroupBinary.two](GroupBinary.v) gives at most two replies to any
one trial at fixed n and p, including p = 0. A body-dependent
acceptance needs at least 12+n+p fuel. At that point all other
bodies can finish comparison. Only one secret can match a given
header. An assumption gives a constant reply. Hence m adaptive
calls distinguish at most 2^m secrets, so m ≥ n.

A stronger obstruction comes from where a comparison can spend
its fuel. Let `label j w` retain the first j bits and then everything
through the next 1 inclusive. If the string ends earlier, keep it
all. Increasing j refines the partition.

Take n = k+r+1, 0 ≤ r ≤ 4 and p+r ≥ 28. There are r+2 labels
per k-bit prefix, according to the first 1 in the suffix or its
absence. Follow the path which always takes the ordinary answer,
a rejection or a timeout determined by the inference floor and
header requirements, or the fixed assumption reply.
[GroupTrace](GroupTrace.v) and [GroupLower](GroupLower.v) prove that
every deviation at one trial lies in one label, computable from
the proposed header. The m guesses on this path and the final
answer must cover all (r+2) · 2^k labels. This proves the lower
bound when the padding constraint is active. For shorter words
the binary bound suffices. The [prefix strategy](GROUP-UPPER.md)
attains the bound, with [PairUpper](PairUpper.v) covering the
special case r = 1.

Fixed batches face a sharper restriction. For p ≥ 24, a trial at
fuel f is constant on the entire chosen class at j = max(0,f−11),
and constant on its complement. [GroupUniform](GroupUniform.v)
and [GroupPartition](GroupPartition.v) prove both facts for the
public result. Remove a question with largest j. Every question
is constant within its chosen class, by refinement. Thus at most
one word of any separated set lies there. Outside that class the
removed question was useless. Inductively m questions separate
at most m+1 words. Testing all words except a default at full
admission fuel attains the bound.

## Why six bits are special

At p ≤ 23, the all-ones header at fuel 11 times out on **011111**
as well as every word starting with 1. The 33rd word defeats the
old bit-by-bit test. [GroupSkew](GroupSkew.v) and
[GroupSixLower](GroupSixLower.v) prove that *any* first trial has
a reply shared by one complete half and at least one word of
the other half. Five remaining binary answers cover only 32 words.

[GroupSixUpper](GroupSixUpper.v) uses the original trial and then
tests 011111 exactly at fuel 18+p. If that fails, the first reply
determines the first bit. Five ordinary follow-ups read the rest.
The upper and lower bounds coincide. For n ≤ 5 ordinary bit probes
and the binary lower bound already coincide.

## Using the extra timeouts

Now let n = k+6, k ≥ 1, M = 2^k and p ≤ 23. There are M possible
prefixes z. At round i from zero through four, try each z followed
by i zeros and 6−i ones. Hold the fuel fixed at **k+11**.

[SpillProbe](SpillProbe.v) proves two facts about a word with
prefix a followed by i zeros, bit x and r = 5−i remaining bits.

* If a = z, the trial times out iff x is 1 **or** all r remaining
  bits are 1. The extra case comes from the right depth charged on
  a mismatched left turn.
* If a differs from z, a timeout requires all six bits after a to
  be 1. This is impossible once i is positive.

A complete round of misses therefore fixes another zero and excludes
the all-ones tail. Exploit this information as follows.

1. On a hit in round zero, try the 2M words ending with five ones
   by exact admission. If all fail, z and a 1 are known. Read the
   last five bits. This costs at most 2M+5 after the hit, within
   the remaining 5M−1 since M ≥ 2.
2. On a later hit the prefix is known. Test the single exception
   with x = 0 and an all-ones tail. Otherwise x = 1. Read the next
   r bits. When r = 1 the previous miss already makes that last
   bit zero. One call then suffices. For r ≥ 2, r+1 ≤ rM−1.
3. After five missed rounds the six bits are all zero. Test M−1
   exact completions and use the last as default.

[SpillRound](SpillRound.v), [SpillStage](SpillStage.v) and
[SpillStrategy](SpillStrategy.v) turn the argument into a strategy
of length 6M−1. At p = 23, fixing the last bit to zero simulates
the p = 24 game on k+5 bits. [GroupOptimum.transport](GroupOptimum.v)
therefore supplies the matching lower bound.

## The shorter games

For p+s = 23 and n = k+6+s, with k ≥ 0, [SpillBound.lower](SpillBound.v)
strengthens the simulation argument to

    worst-case adaptive cost ≥ 6 · 2^k − 1 + s.

After a word of k+5 bits put one zero and then s arbitrary bits.
[SpillGuard](SpillGuard.v) shows that the zero limits the right depth
seen at a mismatch. Each trial can deviate from the ordinary reply
on at most one of the 6 · 2^k labels of the initial word, regardless
of the last s bits. For s > 0 stop the ordinary path with s−1
queries remaining. An untouched label would still contain an entire
family of 2^s suffixes, too many for those remaining binary answers.
All labels must have been visited. With no padding this gives
6 · 2^k + 22 calls at n = k+29.

## Experiments and open question

Run `node indexed/spill.mjs --check --tail`. The [simulation](spill.mjs)
tests a recursive left-first comparison with the known inference
floor. Across all k from 1 through 6 and p from 0 through 23 it
recovered 193,536 secrets in 144 games, with 20,967,444 calls and
the predicted worst case in each. It encountered 1,440 early hits on
a different prefix and 15,120 local exceptions. The
[earlier controls](GROUP-UPPER.md) include direct LeanPort computations.

In five more games, s = 1 through 5 and k = s+1 with p+s = 23,
an experimental strategy met the stronger lower bound on 174,592
secrets. It visits prefixes in ascending order, isolates a set of
possible prefixes on a hit, and uses ordinary probes near the end.
The open question is which k and s permit this bound. A proof
needs to show that earlier misses eliminate every misleading
cross-prefix hit, and to account for the remaining calls on each
branch. Simple bit reading already fails for a six-bit tail.
See [replay](REPLAY.md) for the formal results.
