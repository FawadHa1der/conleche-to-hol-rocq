# Learning several bits from a trial header

In the [admission game](SHAPE-AUDIT.md), the observer only sees the
result of a fresh admission attempt. The reply `Decline OutOfFuel`
can identify a group of candidates. Once a group is known, each
additional query recovers one more bit.

Let the hidden word have length **n = k+r+1** and append **p** zero
turns. For **0 ≤ r ≤ 4** and **p+r ≤ 28**,
[GroupUpper.upper](GroupUpper.v) gives a deterministic adaptive
strategy using

    (r+2) · 2^k − 1 queries.

For example, 64 words of length six with 25 common turns can be
distinguished by 19 queries (k = 2, r = 3). With 28 common turns the
[sharp cost](ShapePadGame.v) is 63. See [the matching lower bounds
and their scope](GROUP.md). The construction below also works with
fewer common turns than the boundary p+r = 28.

## The prefix test

Fix any k-bit string z. Try the opaque header for z followed by r+1
ones, then the same p zeros. Request bit true and use fuel k+11.
[GroupProbe.probe](GroupProbe.v) proves for the actual LeanPort reply

    Decline OutOfFuel   iff   the secret begins with z followed by 1.

The inference cost max(9,n+p−18) is at most k+11. After the target
comparison and two outer forks of the word encoding, a timeout
requires an inner comparison cost **strictly above k+8**. Each
matched bit removes one unit of this bound. At the last tested bit
a shared right turn compares two left leaves for eight units and
adds one for the fork. That alone forces a timeout.

A mismatched turn is asymmetric. If the hidden bit is 1 and the
proposed bit 0, the cost is four. In the opposite direction it is
three plus the right depth of the remaining hidden turns. For j
remaining bits this is at most 4+j. Thus a wrong bit with h more
prefix bits to go costs at most 4+h+r, within h+8 when r ≤ 4.

## Spending the budget

Begin with the 2^k possible prefixes. At each round, test each surviving
prefix for the next bit being 1.

* On a hit, the whole prefix and the next bit are known. Use the
  same test at successively longer prefixes to read the remaining
  bits. Each follow-up tests just the one prefix already learned.
* If every test misses, append a zero to each prefix and start another
  round. The number of prefixes stays fixed.
* When one bit remains, list both completions of every surviving
  prefix. Test all except one using the [exact opaque admission
  test](ShapePad.v) at fuel 12+n+p. Keep the untested word as default.

For M ≥ 1 prefixes, the base case uses 2M−1 calls. A round with r ≥ 1
uses at most M calls before a hit or an all-zero extension. The
remaining (r+1)M−1 calls suffice both for another round on the
shortened suffix and for the r individual bits after a hit.
[GroupUpper.groups](GroupUpper.v) proves the bound for any nonempty
list of equal-length prefixes covering the secret. The strategy type
requires fixed length, so `keep` makes unused calls at fuel zero and
ignores the answers after an early identification.

The [two-bit suffix construction](PairUpper.v) is the special case
r = 1. Its last bit can also be read with one high-fuel test for
acceptance. This construction yields 3 · 2^k − 1 queries for all
p ≤ 27.

## A fifth bit breaks this test

Take k = 0, r = 5 and p = 23. The trial 111111 at fuel 11 times out
on **011111**. The hidden suffix has right depth six and the wrong
first turn costs nine. The test therefore gives a false positive.
[GroupProbe.five](GroupProbe.v) proves this for every p ≤ 23.
[The six-bit lower bound](GroupSixLower.v) rules out any six-call
strategy. [The longer-word strategy](GROUP.md) uses these extra
timeouts to achieve the optimum at p = 23.

## Reproduction

Run from `verification/cloud/lean4lean` using a fresh scratch directory
and a [checked tree](REPLAY.md) containing `Joint.ShapeBase`.

```sh
node indexed/group.mjs --check
node indexed/group.mjs --emit > "$SCRATCH/GroupControl.v"
rocq compile -q -Q "$BUILD/LeanPort" LeanPort -Q "$BUILD/Joint" Joint \
    "$SCRATCH/GroupControl.v"
```

[group.mjs](group.mjs) simulates left-first comparisons with a work
list and the known inference floor. For k and r from 0 through 4,
over every p from 0 through 28−r, it tested 675 games and 49,662
secrets with repetitions. The recovered word and worst-case query
count matched in every game. The simulation stops after learning
the word.

The boundary experiments with p = 28−r also include r = 5 and 6.
Over 86,614 prefix tests there were 80 wrong outcomes at r = 5
and 160 at r = 6, all other cases matching. Across 7,448,804 ordered
word pairs the script tested whether one header causes timeouts on
multiple groups at fuel k+11. This occurred for 1,984 headers at
r = 5 and 3,968 at r = 6. These are finite observations with k ≤ 4
and headers from the word family.

The generated control checks all 96 words at k = 0, r = 4 or 5,
p = 28−r against the all-ones trial at fuel 11. It uses the public
`admit` function directly. All 96 goals passed by `vm_compute` and
reflexivity. These controls are outside the recursive archive counts.
