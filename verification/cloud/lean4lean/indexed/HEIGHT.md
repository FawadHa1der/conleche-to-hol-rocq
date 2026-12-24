# How query height changes the adaptive minimum

With three parameters and successor depth zero, allowing rank three
saves exactly one query. [HeightExact.spectrum](HeightExact.v) gives
the complete tradeoff for matching selectors.

| Largest allowed coordinate b | Least worst-case number of queries |
|---|---:|
| 0 or 1 | No finite budget suffices |
| 2 | 6 |
| 3 or more | 5 |

The inputs are three well-scoped level expressions of arbitrary size,
built from zero, parameters, max and imax. A deterministic machine
chooses a valuation and receives the three numerical evaluations at
once. Its next query can depend on the entire triple. The required
answer is whether the three functions agree **on every valuation**,
even those above the query cap. The machine has no access to syntax.

[HeightLower.height](HeightLower.v) bounds every coordinate on every
branch, including unreachable continuations. Lists may have any length.
Missing coordinates default to zero and only the first three matter.
The [machine model](AdaptiveLower.v) uses exactly n steps. Ignored
empty queries allow an earlier decision to use the same budget.
Thus the existence criterion for height b and budget n is

```
(2 ≤ b and 6 ≤ n) or (3 ≤ b and 5 ≤ n).
```

## Why five calls fail at height two

A solver must accept each diagonal (u,u,u). If two inequivalent
levels u and v give identical readings along that path, the mixed
triple (u,v,u) follows the same path and is incorrectly accepted.
The lower proof constructs such a collision against any five-step
machine. The adversary can keep all three entries of every reply
equal, even though the machine may branch on arbitrary replies.

The unrestricted [order refinement](AdaptiveOrder.v) can break a
positive tie by introducing a three. Instead, [HeightLower](HeightLower.v)
uses [on_grid and same_eval](SharedLevel.v) to reduce each bounded
query to one of the 27 triples in {0,1,2}³. A direct recursive check
over five queries was interrupted after about 295 seconds in scratch.
It provided no proof. The replacement reuses smaller sets of
surviving levels across different queries.

* At depth zero, two surviving expressions need a witness valuation
  where their values differ. At depth k+1, every query must have
  some answer whose surviving set obstructs k further queries.
* An obstruction persists under adding candidates. The proof starts
  from 31 concrete expressions indexed into [roots](AdaptiveLower.v).
  At each split, the chosen answer only has to retain a known smaller
  obstruction.
* Rocq checks 46 sets directly to depth two. The next checks certify
  22 sets at depth three, four sets at depth four and the initial set
  at depth five. The subset tests and all answers are verified inside
  Rocq. The search that suggested the tables need not be trusted.

## Matching strategies and controls

[HeightTree](HeightTree.v) gives a six-call strategy using only
coordinates through two. Its diagonal transcripts separate the 35
semantic columns of [AdaptiveThree](AdaptiveThree.v). Closure under
max and imax covers arbitrary expression size. The compiled machine
rejects immediately on unequal readings, with padding as needed.
The same height check certifies that the earlier five-call strategy
uses coordinates through three. [AdaptiveExact.optimum](AdaptiveExact.v)
already excludes four calls even with unrestricted heights.

At height one, imax(x,y) always agrees with y because a positive y
already equals the largest allowed value. They differ at (2,1,0).
[HeightExact.blind](HeightExact.v) lifts this pointwise collision to
every finite machine. Lowering the height to zero cannot help.

The independent [JavaScript search](adaptive.mjs) can be rerun with
`node adaptive.mjs --check` and its witnesses printed with
`node adaptive.mjs --trees`. The check passed 86,200 ordered triple
replays over arities zero through three and two query regimes.
At arity three, it found 35 columns, a minimum of six using 20
compressed queries and a minimum of five using 26 unrestricted
compressed queries. Positive ranks compress to at most three here,
so the latter run also uses only coordinates through three.
The script does not test the height-one impossibility.

The Rocq modules compile in the order HeightLower, HeightTree,
HeightExact after AdaptiveExact. All 29 printed assumption checks
reported closed under the global context. The result concerns the
numerical matching test. Crossed selectors, general typing and
admission, selector collapse and full port acceptance remain separate.

## Next experiment for larger arities

Partition parameters into nonempty sets A and I. Take the maximum
of all active variables in A and all terms imax(i,a) for i in I
and a in A. Compare this level with each variant that deletes one
term imax(i,a). A deletion can matter only when a is the sole
positive active variable and i strictly exceeds every other variable.
Different deletions should therefore require disjoint witnesses
along the same accepting diagonal. Test this construction at arity
four, then formalize the proposed |A| × |I| lower bound uniformly.
This is a candidate scalable bound. The arity-four optimum remains open.
