# What can one recursor reach from zero?

Take any valid finite [shared block](SHARED.md). On a row with input
level u and output v, the **zero face** consists of the valuations xs
satisfying u(xs) = 0. An empty face offers no step from zero. On every
nonempty face the output has exactly two possibilities.

* It is constant at v(0), even when v(0) is positive.
* It is unbounded. One shared fresh parameter in one original row
  already suffices for total collapse in the declarative world.

Here 0 in u(0) and v(0) means the all-zero valuation. A single observed
rise above v(0) certifies the second case. This resolves the
one-step question even in the presence of an [origin crossing](ORIGIN.md).

## Computing the maximum

[ZeroFace.zero](ZeroFace.v) computes the coordinates that must vanish.
At a parameter, force that coordinate. At max take the union. At
imax ignore the left input and use only the right, since imax(a,b)
vanishes exactly when b vanishes. At successor the face is empty.
The initial test u(0) = 0 accounts for the empty case.

Substitute zero for every forced coordinate and the same fresh
parameter for all others. The resulting diagonal lies on the face.
Every valuation on the face is bounded by some point of this diagonal
on the coordinates in scope. Monotonicity then bounds the old output by
the new one. Apply the existing ceiling classification to the substituted
output. A finite ceiling means the diagonal is constant at v(0). By
monotonicity this pins down every other output on the face. An infinite
ceiling directly supplies arbitrarily high outputs. The lemmas
`optimum`, `increase` and `symbolic` package these implications.

[ZeroFaceBlock.first](ZeroFaceBlock.v) computes the initial segment of
numerical ranks attainable from zero in at most one row application,
including downward closure. If any row has an unbounded face, `fast`
succeeds and `shortcut` uses `SharedTransfer.activate` with the diagonal
substitution to obtain collapse. The theorem `single` gives a valid
one-row subblock with the same property. Otherwise the maximum is
`seed`, the maximum of zero and v(0) over the rows with u(0) = 0.
For the full reachable spectrum, `trimmed` proves that all cuts below
`seed` may be skipped.

## When the search for escape needs only the axes

[ZeroFaceLive.live_exact](ZeroFaceLive.v) calls a coordinate i live
in level w if w(xs) ≥ xs[i] for every valuation. This is a Boolean
syntax test. Successor preserves liveness. Max takes the union. At
imax the right side always contributes, and the left contributes if
the right side is positive at the origin. If i is not live, raising
it alone to any height leaves w equal to w(0).

A row passes `clean` when every coordinate occurring syntactically in
v is live in u or live in v. Arbitrary inputs are allowed with outputs
built using only zero, parameter, successor and max. Guarded outputs
can also pass. For a passing row, escape is equivalent to the existence
of a coordinate live in v and not live in u. Indeed, a gap
v(xs) > u(xs) + depth(v) forces some coordinate occurring in v to
exceed u(xs). It cannot be live in u, so it must be live in v.
Conversely, on that axis u stays at its origin while v grows without
bound. This implication from an axis to escape holds for every row.

[ZeroFaceTotal.exact](ZeroFaceTotal.v) shows that if every row passes
`clean`, total collapse holds exactly when some escaping row has
reachable input rank u(0). Only the cuts below that input rank
need to be checked. Two stronger special cases follow.

* If every input origin is at most `seed`, the axis test alone decides
  collapse, with no numerical cut search.
* If every input origin is zero, collapse is equivalent to `fast`.
  In this class some single original row suffices whenever the whole
  block collapses.

The second case permits positive output origins. These statements
concern declarative environments. They do not establish admission by
an executable checker.

## Sharp examples and finite checks

[ZeroFaceExamples.delayed](ZeroFaceExamples.v) takes u = y and
v = 1 + imax(x,y). The initial maximum is exactly one. Both axes
miss escape. Yet the single row collapses because at y = 1 the
output grows arbitrarily with x. The theorem `two_needed` proves
that every gap needs both coordinates positive. Taking max(v,x)
instead makes x live and satisfies `clean`. The separate example
`positive` exhibits a missed positive cut on the axes and failure
of closure under coordinatewise maximum above cut zero.

Run `node indexed/zero-face.mjs --check` from the lean4lean directory.
The independent program saturates finite evaluation columns, retaining
depth and coordinate masks needed by the tests. Over five arity and
depth settings it checked 241,795 ordered column pairs. It found
42,569 growing faces and 888 delayed one-row collapses in the finite
tests. It also checked 971 ordered pairs of clean row signatures.
These are experiments. The universal statements above use the Rocq
theorems.

## Follow-up

[Axis prefixes](AXIS-PREFIX.md) now answer the question below and
characterize the full class of outputs equivalent to imax-free levels.

Can the numerical prefix in `enabled` also be checked on axes when
the output is built without imax? Try proving that every v(xs) is
attained at the origin or by keeping one coordinate of xs and zeroing
the rest. Monotonicity then ensures the input does not increase, even
with arbitrary imax in u. Combine this with `SharedLevel.leap_clip`
to restrict each retained height at cut b to at most b+1. Allowing all
`clean` rows would fail. Take u = max(x,y) and
v = max(x,imax(1+x,y)). Both variables are live in u, so the test
passes. At (2,1) the row crosses cut two. On either axis the two
levels agree at every height. This is a direct calculation offered
as a control for the next proof.
