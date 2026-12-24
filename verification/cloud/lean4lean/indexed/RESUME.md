# Admission after a binder comes into view

A proposed theorem type can begin with a beta redex, exposing a
product only after a cheap reduction. If comparison then needs to
descend under the binder, the earlier positive procedure can miss
the declaration at every budget.

[ResumeCompare](ResumeCompare.v) resumes comparison when both heads
are products or both are lambdas. It compares the domains first and
then the bodies in the context extended by the left domain. It uses
the original checker predecessor for binder callbacks, including
binders exposed by a later lazy delta transition. The remaining
round count controls the transitions.

## Sound preparation

[ResumeBatch.improves](ResumeBatch.v) preserves every positive result
of the earlier preparation at the same two budgets. Given a certified
chunk history, successful preparation at sweep budget b and depth
parameter n entails successful public batch checking at fuel n+2,
a reconstructed certified extension, correspondence and soundness.
`solved` and `extension` discharge the earlier
[missed proposal](LazyChecks.v) with one sweep and public fuel twelve.
The trace length after the extension is ten.

[JointStream](JointStream.v) also preserves the
[active completion result](COMPLETION.md) for such extensions when
the initial history satisfies the restriction on singleton recursors.
A failed preparation in general supplies no public rejection certificate.

## A family with a complete answer

[ResumeDelay.claim](ResumeDelay.v) uses the environment of
[BodyConvertedChecks](BodyConvertedChecks.v). It proposes the
[BinderFuel](BinderFuel.v) theorem with k intervening binders, j
inner wrappers around the final alias and m+1 extra beta wrappers
around the *entire* header. The four routes Direct, ViaP, ViaQ and
ViaR have alias counts c = 0, 1, 2, 3. The domain can use either the
matching selector or the crossed one.

Let H be the original [header threshold](BinderFuelResult.v).
The easy case means matching, c = 0 and j = 0.

| Case | H |
|---|---|
| Easy | max(2,k+1) |
| Other matching | k + max(4,2+c,j+s) |
| Crossed | k + max(7,j+s) |

Here s is 4 for c = 0 and 3 otherwise.
[ResumeCost.admission](ResumeCost.v) proves the full public verdict
at all fuels, with threshold F = max(3+max(k,m), H). Below F the
result is `Decline OutOfFuel`. At or above F it is acceptance of
the exact output for matching selectors and `Reject TypeMismatch`
for crossed ones.

For this family [ResumePrepare.exact](ResumePrepare.v) proves both
directions between successful preparation and successful admission
for any positive sweep budget and any public fuel ≥ 2. One sweep
therefore suffices. [ResumeFamily](ResumeFamily.v) and
`ResumePrepare.strict` prove failure of the older procedure at every
budget outside the easy case, even when the public verdict is positive.

## Equal numbers of delays can have unboundedly different costs

On the matching ViaP route, use k+1 outer wrappers and none inside.
The least public fuel is k+4. Keep one wrapper outside and move k
inside the same product spine. The threshold becomes max(k+4,2k+3).
At k = 10 the two thresholds are 14 and 23. At fuel k+4 the first
declaration succeeds and the second declines whenever k ≥ 2. This
is [a theorem about admission](ResumePrepare.v), including header
checking and inference. It does not assert completeness of conversion
or admission beyond this family.
