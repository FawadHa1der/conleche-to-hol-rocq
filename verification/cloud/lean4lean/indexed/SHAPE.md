# Which parts of an arrow tree does the checker see?

A recursor returns an identity proof. Its evaluator can select that
proof without inspecting a single arrow in its type. To admit the
same call as a theorem, LeanPort needs **one extra unit of fuel per
edge on the longest path**. To reject it, the checker may stop at the
first mismatched domain or spend arbitrarily much fuel on a different
path in the proposed statement.

[One value, many types](../arrows/README.md) used a collapse of types
to give compiled untyped programs arrow-tree types. Its [typing
criterion](../arrows/Universal.v) and [weak-head correspondence](../arrows/WeakHead.v)
concern that embedding. Here we work in
the certified seven-action history [`BodyChecks.ds`](BodyChecks.v).
In this family, definitional equality of the result types recovers
the **entire tree**. These results concern the checker and declarative
rules of LeanPort for this recursor family. The full port remains open.

## Two independent trees

Interpret a leaf as the indexed proposition B(i) and a fork as an arrow.

    A_leaf(i)     = B(i)
    A_(a → z)(i)  = A_a(i) → A_z(i)

For the body tree t, the [motive](ShapeBase.v) takes an index i and
a proof of B(i), then returns A_t(i) → A_t(i). Each right turn in
the tree crosses a binder, so the open index at a leaf increases by
one for every right turn. The two minors are identity functions with
domains A_t(true) and A_t(false).

The call `gate t k c j b` supplies a written index computing the bit c
after k delays and a major choosing constructor b after j delays.
The requested statement `statement u d` is A_u(d) → A_u(d), for an
independently chosen tree u and bit d. Write `arm u d` for its identity
and `target` for the unreduced motive applied to the written index
and major. Define two tests.

    Q = (t = u and c = d)
    M = (c = b and Q)

Weak-head evaluation follows b. Raw conversion against the requested
identity follows Q. Its proof-irrelevance shortcut assumes typed inputs
and compares the type still carrying c. Checking the call at the
requested statement requires M. Consequently, when c differs from b,
raw conversion can report true against one identity and false against
the very identity evaluation returns. [This disagreement](ShapeBridge.v)
requires an ill-typed call in this family.

## Exact fuel for every outcome

Write H, L and R for the depths of a deepest, leftmost and rightmost
leaf of t. A lone leaf has all three depths zero. E(t) is zero for
trees with at most 24 forks. For a larger tree a → z it is
1 + max(E(a), E(z)). This term comes from a bounded alpha comparison
on the two minor types. The [original experiments](MOTIVE-TREES.md)
missed it. [The first counterexample](SHAPE-ALPHA.md) has 31 forks.

The [inference threshold](ShapeAlphaRange.v) I and the successful
admission threshold D are

    T = max(9, 5+k)
    I = max(T, 5+R, 3+E(t))
    D = T + H.

To compare two different shapes, fix k, c and d. Let F(t,u) measure
[conversion of the two trees](ShapeCross.v) at the written index
and the requested bit respectively. The order matters.

    F(leaf, leaf)   = max(8, 4+k)
    F(leaf, x → y)  = 3
    F(a → z, leaf)  = 3 + R(z)
    F(a → z, x → y) = 1 + max(F(a,x), F(z,y))   if a = x and c = d
                      1 + F(a,x)                 otherwise

Both children get the same remaining fuel. The right child is visited
only after the domains agree. For the whole target, type check and
[declaration preconditions](ShapeSubmit.v), use

    C = max(1 + F(t,u), 3+R)
    P = max(I,C) if c = b, otherwise I
    B = max(2, 1+R(u)) for a theorem, otherwise 2.

For u = t the [target comparison](ShapeTarget.v) simplifies to
C = max(3+R, T + (H if c = d else L)). When M holds, C = P = D
and D covers the header check B.

| LeanPort operation | First decisive fuel | Result there and above |
|---|---|---|
| [`whnf`](ShapeRun.v) on the call | 3+j | `Accept (arm t b)` |
| [`infer`](ShapeInfer.v) on the call | I | `Accept target` if c = b, else mismatch |
| [`defeq`](ShapeTarget.v) of target and statement | C | `Accept Q` |
| [`defeq`](ShapeRaw.v) of call and identity | 1+C | `Accept Q` |
| [`check`](ShapeMixed.v) at the statement | P | `Accept tt` if M, else mismatch |
| [`check_defeq`](ShapeMixed.v) with the identity | 1+D if M, else P | `Accept tt` if M, else mismatch |
| [`admit`](ShapeMixAdmit.v) at the statement | max(B,P) | Accept the proposed extension if M, else mismatch |

Every lower fuel returns `Decline OutOfFuel`. Mismatch means
`Reject TypeMismatch`. In the two raw rows Q is a Boolean, so even
false is an accepted answer. Admission covers theorems, safe opaque
entries and safe ordinary definitions with arbitrary hints at the
designated fresh name. The extension prepends that exact declaration
to `ds`. All rows use empty universe parameters and term context.

For example, take t to be a leaf and u a chain of n+1 right turns,
with k = 0 and all bits equal. Raw comparison against the identity
returns false from fuel 5. Exchanging the trees raises that threshold
to 5+n. In the original order an opaque entry is rejected from fuel 9,
while a theorem waits until max(9, 2+n). [`delay`](ShapeMixAdmit.v)
proves these differences for every n and j.

## What fuel measures

The universe of a tree replaces each leaf by zero and each fork by
`imax`. [ShapeLevel.expand](ShapeLevel.v) normalizes `imax a (univ t)`
at any offset h and prefix p from fuel 1+R, independently of a.
Offset zero yields the empty list. A positive offset yields **2ᴿ
copies** of `SubConst p h`. Thus a linear fuel threshold can coexist
with exponential output size. The statement's universe is the case
a = `univ t`. Testing it against zero succeeds from fuel 1+R.

## What the checked equivalences establish

[ShapeRun.result_read](ShapeRun.v) identifies the returned arm with
the unique active weak-head normal form, without a typing premise.
Given the certified reading of `ds`, [inference](ShapeBridge.v)
succeeds exactly when the term has a declarative type and fuel covers I.
[ShapeDeclApart](ShapeDeclApart.v) proves that typing at the requested
header and equality at some common type with its identity each amount
to M. Public checked equality adds the bound 1+D. Public admission
adds D and returns exactly the proposed history with a well-formed
derivation for its scanned trace.

The distinction between a trace and its endpoint matters. [One sound
environment](SHAPE-HISTORY.md) can represent 2ⁿ proposed histories
whose scans all differ. Only one has a well-formed derivation.
[Adaptive admission tests](SHAPE-AUDIT.md)
ask how many queries can recover a hidden tree when the observer
can vary the proposed header and the fuel.
