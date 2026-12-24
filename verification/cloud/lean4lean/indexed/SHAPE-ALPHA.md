# How much inference fuel can tree depth hide?

Take a [dependent tree motive](SHAPE.md) with all leaves in the same
computed fibre. Even with the same number of forks and the same
maximum, leftmost and rightmost depths, the required inference fuel
can take **21 consecutive values**. The reason is the bounded alpha
comparison of each closed minor's type with its own expected type.

The [original forecast](MOTIVE-TREES.md) passed 1,304 finite cases.
It missed a cost that grows without bound on left combs. This note
concerns the public LeanPort `infer` function and its fuel parameter.
The term is the fully applied recursor of [ShapeBase](ShapeBase.v).

## Smallest counterexample

Fix zero delays. Write N for the number of forks. Start with one leaf
and add N forks, each with the previous tree on the left and a leaf on
the right. Take the major and the written index to agree.

| N | Right depth | Forecast | Actual first accepting fuel |
|---:|---:|---:|---:|
| 30 | 1 | 9 | 9 |
| 31 | 1 | 9 | 10 |
| 40 | 1 | 9 | 19 |
| 100 | 1 | 9 | 79 |

[ShapeAlphaSharp](ShapeAlphaSharp.v) proves that the error at any
fixed N is at most max(0, N−30), attained by this comb. No smaller
tree than the 31-fork example can refute the inference forecast at
any index delay. The first decisive response to a mismatched major
is a type mismatch at exactly the same fuel.

## Where the missing cost enters

Give a tree t the closed leaf type B(d) at a constructor's index d.
Its syntax contains 9 nodes per leaf and one per fork. The node count
is therefore S(t) = 10N + 9. [ShapeAlphaBase](ShapeAlphaBase.v) shows
that the bounded comparison visits the left subtree first and shares
its remaining budget with the right. The short test succeeds exactly
when S(t) ≤ 256, equivalently N ≤ 24.

An inconclusive test on a product leads to conversion of its domain
and codomain. Each gets a fresh 256-node test and one less unit of
conversion fuel. Define E(t) recursively.

    E(t) = 0                                  if S(t) ≤ 256
    E(a → b) = 1 + max(E(a), E(b))            otherwise

Thus [comparing this type to itself](ShapeAlpha.v) takes 1 + E(t)
fuel. A minor is an identity at t, so its closed type uses **t → t**.
After beta reduction the two sides of this comparison are identical.
They can still exceed the alpha budget. The minimum cost of the
[front of the call](ShapeFront.v), through both minors, is

    max(5 + R, 2 + E(t → t))

where R counts right turns along the rightmost path. The first term
comes from [checking the motive](ShapeFrontStart.v). For index delay
k, [ShapeInfer](ShapeInfer.v) and [ShapeAlphaRange](ShapeAlphaRange.v)
give the minimum decisive fuel for the full call.

    I(t,k) = max(9, 5+k, 5+R, 3+E(t))

The last term uses E(t) alone. If t → t already fits, E(t) is zero
and the floor of nine covers the difference. Otherwise the outer
product adds exactly one to E(t).

## Sharp bounds even with fixed depths

Let H count the edges to a deepest leaf. A subtree passing the quick
test has height at most 24. A subtree failing it has at least 26
leaves and hence height at least five. The resulting bounds are

    max(0, H−24) ≤ E(t) ≤ max(0, H−4).

At fixed H and k, the difference in I between any two trees is at
most **26**. Opposite combs attain this at k = 0 for every H ≥ 31.
Fixing R as well reduces the maximum difference to **20**.
[ShapeAlphaTwins](ShapeAlphaTwins.v) attains it while also preserving
the leftmost depth and total size.

[ShapeAlphaSpectrum](ShapeAlphaSpectrum.v) proves more. Fix H ≥ 31,
leftmost depth H, rightmost depth one, k = 0 and exactly H + 20 forks.
The set of possible inference costs is precisely the integer interval
**[H−21, H−1]**. For any pair of trees differing by twenty fuel
units at fixed H, R and k, the more expensive tree must have at
least H + 20 forks.

To realize offset i from 0 to 20, put m = 20−i. Build a bottom
subtree with 25+m forks and height and leftmost depth 5+m. Its two
children both fit the alpha budget, so it contributes just one unit
to E. For m = 0 use a complete tree of height four and a nine-fork
tree of height four as children. For positive m use a left comb
with 4+m forks and a fixed twenty-fork tree of height five. Finally
extend the bottom with H−25+i forks on the left spine. This preserves
the advertised dimensions and gives exactly H−21+i fuel.

## Independent controls

[shape.mjs](shape.mjs) traverses the expanded node structure for
closed products and simulates the bounded alpha comparison. It
checks the conversion threshold and one unit below. It combines that
measurement with the remaining terms of the inference formula. It
does not implement a general type checker.

The run covered all 2,056 ordered trees through eight forks, both
comb orientations through 96 forks, both fixed-size witnesses and
all 21 offsets at each height from 31 through 96, plus 4,096 seeded
samples. In 7,864 cases including repetitions it counted 161,593,765
node visits. The formula changed the old forecast in 4,410 cases.
The sample is deliberately biased toward long spines.

A separate generated test uses LeanPort's public `infer` directly on
the 30- and 31-fork combs and all 21 offsets at height 31. The 46
goals check the exact returned type and exhaustion one fuel lower.
All passed by `vm_compute` and reflexivity. These finite controls are
outside the recursive [archive counts](REPLAY.md).

From `verification/cloud/lean4lean` use a fresh scratch directory and
a build containing `Joint.ShapeBase`.

```sh
node indexed/shape.mjs --check
node indexed/shape.mjs --emit > "$SCRATCH/ShapeAlphaProbe.v"
rocq compile -q -Q "$BUILD/LeanPort" LeanPort -Q "$BUILD/Joint" Joint \
  "$SCRATCH/ShapeAlphaProbe.v"
```

With Node 24.22.3 the SHA-256 of the generated source was
`f26c1ef6c04f0c48df823f2cf70441f06ccfdf228953678643cf5297ccb7fbb9`.
