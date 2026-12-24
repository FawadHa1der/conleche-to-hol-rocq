# When does a neutral argument hide the universe test?

An application of a bound variable can force a conversion **while
checking the proposed type itself**. In the family below, a crossed
selector at that step can mask an arbitrarily expensive universe
test. If the crossing occurs later, in proof conversion, the universe
test still runs.

## Family

Work in the certified nine-action environment of
[BodyConvertedChecks](BodyConvertedChecks.v). Take any delayed
[trial](DomainPair.v) a, with source spelling A = `src a`, proposed
spelling A′ = `dst a` and comparison cost C = `charge a`. Take any
finite [domain tree](DOMAIN.md) t. Write T and T′ for `allP src t`
and `allP dst t`. The [new declaration](NeutralDomain.v) has the
following form.

```text
proposed type   ∀ (x : A′) (F : A → Prop), F x → T′
witness         λ (x : A) (F : A → Prop) (_ : F x), proof_term t
inferred type   ∀ (x : A)  (F : A → Prop), F x → T
```

The two spellings of `F x` are identical. It is the binding of x that
differs. In the proposed header the checker infers A′ for x and
compares A with A′. In the witness both sides are A.
[app_type](NeutralDomain.v) derives the actual comparison in the
two-binder context, including both lifts. Product traversal reuses
the same inference methods. The application comparison receives the
predecessor of the public fuel. Even when A is too large for the
fixed alpha shortcut, the reflexive comparison fits this budget once
the header has passed.

## Exact public outcome

[NeutralDomainAdmit.admission](NeutralDomainAdmit.v) covers every
public fuel f.

1. Below 1 + C, decline with `OutOfFuel`.
2. If a is crossed, reject with `TypeMismatch` here. No cost from t
   affects this threshold.
3. Otherwise require f ≥ 3 + `DomainTreeAdmit.total t`. Decline with
   `OutOfFuel` below this second bound.
4. Accept the specified environment exactly when all leaves of t
   match. A crossed leaf gives `TypeMismatch`.

For matching a, the two bounds combine by maximum. The second adds
three binders to the earlier cost. In detail, the proposition guard
needs 3 + `spine t` and comparing the conclusion needs 4 + `fee t`.
[NeutralDomainCompare](NeutralDomainCompare.v) derives both bounds
and proves an exact criterion for the resumed comparison procedure.
Only a header that synthesizes successfully reaches the guard.
The formula concerns the checker's fuel, which does not charge
structural traversal of every expression node.

## Separating the stages

[NeutralDomainControls](NeutralDomainControls.v) proves the following
examples for every natural k. The tail `skipped k` has a crossed
left leaf and a right leaf of width 6 + k.

* With `a = crossed`, the declaration rejects already at fuel 8,
  although a separate universe check of the candidate level would
  decline until fuel 13 + k.
* With `a = left`, the header succeeds at 5 and comparison of the
  complete types returns false at 13. Public admission declines at
  12 + k and rejects at 13 + k.
* With `a = left` and a single delayed leaf `deep k b`, changing b
  switches between acceptance and rejection at 12 + k.

The first two tests rule out a universal rule to charge every final
guard, or to skip it after every mismatch. A prediction must also
locate the mismatch in the declaration checker.

## Computational controls

Direct `Eval vm_compute` on the public `admit` function at k = 8
gave these outcomes. The table summarizes the sampled fuels only.

| First binder | Tail | Out of fuel | Type mismatch | Accepted |
|---|---|---|---|---|
| crossed | skipped 8 | 0, 1, 7 | 8, 12, 13, 20, 21 | |
| left | skipped 8 | 0, 1, 7, 8, 12, 13, 20 | 21 | |
| left | Tip (deep 8 true) | 19 | | 20, 21 |
| left | Tip (deep 8 false) | 19 | 20, 21 | |

A larger direct evaluation at width 140 was stopped after the worker
grew past 3.6 GiB. No direct evaluation result is claimed at that
width. For `a = Try 0 ViaP 140 0 b` and `t = Tip left`, rewriting by
the general `admission` theorem instead reduces the test to arithmetic.
A scratch proof of the four boundary outcomes closed with
`rewrite !NeutralDomainAdmit.admission. repeat split.` For matching b,
144 declines and 145 accepts. For crossed b, 147 declines and 148
rejects. The general proofs above cover unbounded widths.

## Certified preparation

[NeutralDomainPrepare.exact](NeutralDomainPrepare.v) gives equivalence
of successful resumed preparation and public admission at every
positive sweep budget and every public fuel n + 2. The `extension`
theorem yields a ten-action certified history, successful batch check,
chunks, rebuild, correspondence and soundness on acceptance.
[NeutralDomainControls.strict](NeutralDomainControls.v) separates the
earlier and resumed procedures already at header synthesis. For a
matching nontrivial alias or inner wrapper and a matching tree, the
earlier procedure misses the application at every budget. The resumed
procedure succeeds once the header comparison fits.

## Remaining boundary

This construction keeps the domain A of F closed and leaves F x
unchanged between the two types. The witness abstracts over a proof
of F x without using it in the tail. The next step is to put a beta
wrapper around just one occurrence of F x. Determine whether comparing
a neutral application with its wrapped spelling forces any extra
inference on x in the source context. Test a crossed leaf and a
width large enough to exhaust the guard. The results above leave
general dependent admission open.

## Pilot for the wrapped application

For the next test, replace the proposed occurrence of F x by
`wrappers j atom`, using the identity on Prop, leaving the witness
unchanged. Direct evaluation with a = `left` and t = `Tip left`
gave the following least successful fuels in the tested ranges.

| Number of wrappers j | Open comparison (0 through 9) | Public admission (7 through 13) |
|---:|---:|---:|
| 0 | 1 | 9 |
| 1 | 4 | 9 |
| 2 | 5 | 9 |
| 3 | 6 | 9 |
| 4 | 7 | 10 |

The open comparison uses `ctx (src left) left` and compares the bare
application on the left with the wrapped one on the right. A local
Rocq prototype also closed the comparison at every positive j with
threshold j + 3. This prototype is outside the archived replay.
The admission column is experimental. The proposed general rule for
matching a is to include a third demand j + 6 when j is positive.
Try proving it by exposing j identity applications with
[BinderFuelBase.unbox](BinderFuelBase.v). The comparison callback
uses inference without checking arguments. Preserve the full
application check during header synthesis when extending this test
to `admit`.
