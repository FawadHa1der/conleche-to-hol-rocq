# When the two identity proofs are interchangeable

The [index-dependent call](Motive.v) has three choices. The written
index computes c, the major computes b, and the requested statement
picks d. In the certified seven-action history of [BodyChecks](BodyChecks.v)
all three are Boolean. The index and major can take independent,
arbitrarily long delays k and j.

[The reading and reduction proof](MotiveDecl.v) and
[the declarative typing proof](MotiveDeclExact.v) give these exact
answers for every k and j.

| Question | Answer |
|---|---|
| Which active weak-head normal form is reached? | The identity at B(b) |
| Does the call have any declarative type? | Exactly when c = b |
| Does it have type B(d) → B(d)? | Exactly when c = b = d |
| Is it definitionally equal at any common type to the identity at B(d)? | Exactly when c = b = d |
| Are the two resulting identities at b and d definitionally equal at any common type? | Exactly when b = d |

Here B(b) abbreviates the indexed carrier applied to the corresponding
closed selector. All typing and definitional equality claims use zero
universe parameters and an empty term context. Active evaluation uses
the rules of the seven-action history and needs no typing premise.
The theorem at the matching header extends that history by one entry,
preserving certification, reconstruction and correspondence.

## Why typing can see the difference

The eliminator forces its major. The major reduces to the b constructor
and the active iota step selects the corresponding minor without
inspecting the written index. In contrast, inversion of a typing
derivation requires that the major already live in the written fibre.
The index path converts that fibre to B(c). Uniqueness of the major's
type, injectivity of the carrier and separation of the two projections
then force c = b.

Conversely, the motive is well formed under its two binders. At each
constructor the two beta steps expose exactly its own implication.
Hence the identity minors are valid and a matching call is typable.
Preservation along the active path gives the type of its answer.
Injectivity of the function domain recovers the carrier again, so no
other requested fibre is possible.

This distinguishes the ill-typed case from an equality between typed
proofs. Even when c differs from b the call reaches the b identity,
but it cannot be definitionally equal to *either* identity at any
common type. Raw executable comparisons in the
[finite experiment](MOTIVE.md) have a separate interface.
