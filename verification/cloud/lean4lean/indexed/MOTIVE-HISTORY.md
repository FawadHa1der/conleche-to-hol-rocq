# An opaque body can disappear from a sound endpoint

Fix a requested statement B(d) → B(d) in the
[dependent-motive family](MOTIVE-DECL.md). Consider two candidate
eighth declarations. Each is opaque, submitted at the same fresh
name. Its major chooses d and its index carries delay k. The major's
delay j is also fixed. The candidates differ only in which Boolean
the written index computes.

| Observation | Matching index d | Opposite index |
|---|---|---|
| Public weak-head evaluation of the body before extension | Identity at B(d) from fuel 3 + j | Same, at every fuel |
| Ordered list of signatures | Same | Same |
| Equation list | Same | Same |
| Rebuilt semantic environment F | Same | Same |
| Correspondence with F | Holds | Holds |
| Well-formedness and soundness of F | Hold | Hold |
| Well-formed history for the scanned declarations | Exists | Impossible |

[MotiveDeclOpaque.mismatch](MotiveDeclOpaque.v) proves all these
claims together, for every k, j and d. In particular the scanner
still distinguishes the two values. The loss occurs during
structural replay. It installs an opaque constant with its type and
no equation for its body. A declaration trace retains the body, and
validating the trace requires a typing derivation for it.

This gives a limit on endpoint audits. Testing all the observations
above the last row cannot establish validity of the scanned history.
Even the joint observation leaves the two candidates indistinguishable.
For the rejected candidate we construct a proposed history directly.
There is no assumption that admission ever returned it.

## General result for adding one declaration

[MotiveDeclHistory](MotiveDeclHistory.v) starts with any certified
history. Assume a fresh name and successful reading of the proposed
header and value at the declaration's universe parameters. For an
ordinary definition, theorem or opaque entry, the following are
equivalent.

1. The value has the proposed type in the old semantic environment.
2. The new concrete history scans to a trace with a LeanPort
   `VEnvDeclsWF` derivation.
3. The new history admits a certificate, including injectivity at its
   endpoint.

Forward construction uses the scheduled declaration theorem. In
reverse, inversion recovers a valid prefix. Uniqueness of semantic
replay identifies its environment with the old one. This argument
requires no injectivity hypothesis for the new endpoint in item 2.
Structural reconstruction and `corresponds` already follow from
freshness and readability alone over the certified prefix.

The claims concern the history reader's ordinary entries. They do
not classify primitive declarations or promise public acceptance of
every well-typed declaration. The theorem style has additional
executable checks, including its proposition test.

## Later declarations cannot recover the evidence

Take *any* list p of later declarations with `scan p = Some t`.
Histories here are newest first. The hypothesis makes the boundary
between p and the old declarations explicit. In particular no
inductive block can straddle it. No typing condition on p is needed
to show that the ordered signatures, equations and rebuild result
remain identical after adding p to both candidates. Both rebuilds
may fail.

[MotiveDeclFuture.classify](MotiveDeclFuture.v) goes further. The
extended opaque history for k, c, j, b, d has a certificate exactly if
c = b = d **and** the same p extends the canonical body at k = j = 0,
c = b = d to a certified history. The proof replaces an older trace
by another one reaching the same intermediate environment. The
later derivation and final injectivity proof can then be reused.

If p preserves the good certificate, `persists` shows that both
extended histories reconstruct the same well-formed, sound F with
all the recorded correspondences. The bad history still has no
`VEnvDeclsWF` derivation. The general `no_repair` lemma proves this
last impossibility even for extensions that fail certification on
both sides.

These statements concern structural observers and declaration
histories. No general equivalence of arbitrary future executable
queries is claimed. The invariant to retain at a checkpoint is the
link from the scanned trace to its derivation.
