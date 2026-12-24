# One sound environment, exponentially many proposed histories

Fix a Boolean d and a word u of n bits. There are 2ⁿ proposed opaque
histories with distinct scans, the same signatures and equations, and
the same reconstructed environment F. Every body has a type. Every
history satisfies `corresponds` with F, and F is well formed and sound.
**Exactly one history has a derivation of `VEnvDeclsWF` for its scan.**

[ShapeHistoryWords.unconditional](ShapeHistoryWords.v) proves this
for all n, including zero. The construction uses the seven declarations
of `BodyChecks.ds` and one fresh opaque entry. The histories are
constructed directly. The theorem makes no claim that executable
admission returns an invalid history.

## Where the histories differ

In the [tree family](SHAPE.md), write Aₜ(i) for the arrow tree t with
B(i) at each leaf. Fix the header Aₓ(d) → Aₓ(d) for tree x. The body
`gate t k c j b` carries its own tree t, a written index computing c
after k delays, and a major choosing b after j delays.

In the certified LeanPort environment for `ds`, with zero universe
parameters and empty context, the declarative conditions are exact.

| Question | Necessary and sufficient condition |
|---|---|
| Does the body have any type? | c = b |
| Does it have the requested header? | t = x and c = b = d |
| Is it definitionally equal to the identity on Aₓ(d) at some common type? | t = x and c = b = d |
| Is it definitionally equal to another call `gate x k' c' j' d` at some common type? | t = x and c = b = c′ = d |

[ShapeDeclExact.exact_wf](ShapeDeclExact.v) gives the first row.
[ShapeDeclApart](ShapeDeclApart.v) proves the remaining rows.
Its key step, `recover_tree`, works under arbitrary well-formed
contexts. A leaf cannot convert to a product. At a fork, product
injectivity separates the domains and lets the proof recurse on the
codomains under a new binder. Once the shapes agree, a path to the
leftmost leaf suffices to distinguish the two closed indices.

[ShapeHistoryApart.validate and certify](ShapeHistoryApart.v) lift
the second row to two equivalent tests for the extended history.
One asks for a well-formed derivation of the scanned trace in some
environment. The other asks for a certificate, including endpoint
injectivity. The equivalence holds for an ordinary definition, theorem
or opaque entry. Structural replay of an opaque entry retains the
header and drops the value, so changing t alone can break both tests
without changing the reconstructed environment.

## Counting the lost distinctions

Start with a fork of two leaves. Read a word w from right to left.
For each bit add a fork with the old tree on the left for 0 or on
the right for 1, and a leaf on the other side. Call the result T.
Set `code w = fork leaf (fork T leaf)`. The turns can be decoded
uniquely. All words of length n give trees with n + 3 forks, maximum
depth n + 3, leftmost depth 1 and rightmost depth 2.

Use x = `code u` and t = `code w` for every n-bit word w, setting
c = b = d and k = j = 0. The only valid choice is w = u. For example,
u = 010 gives eight distinct scans. All eight bodies infer from fuel 9
and return an identity from fuel 3. The identity's domain annotation
reveals the body tree. In general, [`inference_fee`](ShapeHistoryWords.v)
and [`infer_call`](ShapeInfer.v) give the same inference threshold
`max(9, 5 + k, n − 18)` for all words of length n, using natural
subtraction. With k = 0 the threshold first exceeds 9 at n = 28.

There is a separate way to hide a mismatch even from evaluation of
the body before extension. Keep the shape fixed and change only the
written bit from d to its opposite, with b = d. As in the
[earlier single-leaf example](MOTIVE-HISTORY.md),
[ShapeHistoryFuture.mismatch](ShapeHistoryFuture.v) proves identical
public weak-head results at every fuel in every ambient context, yet
only the matching history can be certified.

## Adding later declarations

Let p be a newest-first list of later declarations with
`scan p = Some ts`. This keeps the boundary between declaration
blocks intact. [`same_outputs`](ShapeHistoryApart.v) preserves equality
of signatures, rules and rebuild results across body choices, even if
both rebuilds fail. For any particular F, `classify_shapes` says the
extended history has a certificate at F exactly when t = x, c = b = d
and the same p gives a certificate at F for the canonical body
`gate x 0 d 0 d`.

Consequently [`many`](ShapeHistoryWords.v) preserves the full 2ⁿ
construction whenever p preserves the certificate for w = u.
This concerns structural replay and history validation. Equivalence
of arbitrary future executable queries remains outside its scope.
