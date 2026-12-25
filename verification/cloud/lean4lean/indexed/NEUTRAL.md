# When does a wrapper preserve universal computation?

A forwarding definition can expose its argument. A monomorphic
assumption can accept exactly the same argument type and leave
that argument unevaluated. This distinction is visible to LeanPort
even when admission, typing and conversion all succeed.

[NeutralProbe.exact](NeutralProbe.v) decides the following property
of a public batch and a chosen call word. Take any closed untyped
lambda program and annotate every binder by an arbitrary finite
arrow tree with bottom at its leaves. Wrap the resulting expression
in the call word. Does LeanPort's public weak-head evaluator succeed
at some fuel exactly when the original program weak-head halts?

The procedure receives admission fuel, the selected prior names, the
common arrow domain, the old environment, raw requests and the word
of indices. It computes its answer from the graph. No execution of
an unbounded lambda term is required.

| Result | Meaning |
|---|---|
| None | Grammar, admission or index-range check failed |
| Some (out,true) | Admission produces out and all closed programs preserve and reflect halting |
| Some (out,false) | Admission produces out but the wrapper makes the halting test constant |

The same Boolean works for every assignment of binder trees that
erases to the input program. In particular, choices can depend on
the entire program. The result concerns **raw execution**. It
requires no successful type check on an arbitrary lambda program.
The [universal typing theorem](../arrows/Universal.v) remains
conditional on the selector hypothesis. None of the hostile
environments acquires a public admission proof from this result.

## The two probes

Write I for the closed identity and Ω for self-application of
the duplicator. Let d count unfolded forwarding definitions and
r be the unexpanded word when expansion first stops. Let R be
the public normal round limit.

| Condition | Wrapped I | Wrapped Ω | Success on an arbitrary closed input |
|---|---|---|---|
| d ≥ R | No | No | Never |
| d < R, r nonempty | Yes | Yes | Always |
| d < R, r empty | Yes | No | Exactly source weak-head halting |

Each entry refers to existence of some successful fuel.
[NeutralScott.probes](NeutralScott.v) proves equivalence between
the last row, separation of the two probes and universal reflection.
There is no fourth case. [NeutralScott.classifier](NeutralScott.v)
transfers the Scott self-application obstruction. In the last row no
closed lambda discriminator can pick the correct continuation for
every quoted closed program under the stated observation contract.
In either constant case every closed candidate meets that contract
vacuously. The contract compares termination of continuations.

The always-successful case can still preserve information in its
**returned syntax**. [NeutralImage.image](NeutralImage.v) identifies
the exact result for supported open labelled programs in assumption
slots. With a residual, it is the entire residual applied to the
original argument. With no residual, it is exactly an emitted
labelled weak-head normal result reachable from the argument.
[NeutralImage.exhausted](NeutralImage.v) characterizes failure with
OutOfFuel at every fuel. The expression result carries more
information than the Boolean observation above.

## Which declarations participate?

A selected first-visible row is either a monomorphic assumption
of type A → A or a forwarding definition of that type whose body
applies a word of earlier unary names to its argument. Both kinds
may occur in the selected prior table and in the new batch. A is
one common bottom-painted arrow tree. Selected names are distinct.
Unrelated rows can be unreadable or cyclic. A deeper matching row
cannot repair a bad first hit.

* [NeutralRead.slice](NeutralRead.v) characterizes the selected
  rows. An assumption has no body. A definition with empty word
  is the identity and costs one unfolding.
* [NeutralBatch.public](NeutralBatch.v) proves the chronological
  order, freshness, ordinary-name and fuel conditions for batches.
  The price of an assumption is two. A definition uses the earlier
  forwarding price. Batch fuel is their maximum.
* [NeutralRaw.exact](NeutralRaw.v) intersects the raw syntax grammar
  with success of the real check_declarations at the given fuel,
  including the exact output table. [NeutralBridge.threshold](NeutralBridge.v)
  proves the sharp threshold for a successful input.
* [NeutralBridge.recognized](NeutralBridge.v) preserves earlier
  successful lookups and recovers the selected output dictionary.
  Given a chunked and certifiable prior, the extension is certified.
  For an in-range word and a successfully checked local call,
  [NeutralTyped.checked](NeutralTyped.v) gives the typed trace,
  exact recheck and conversion prices, and execution equations.

The automatic prior selection in [SLICE](SLICE.md) handles the
definition-only grammar. This mixed reader still takes the prior
names and A as inputs. Native hooks on bare constant arguments
fall outside the local program theorem.

## Calculating the untouched word

[NeutralCost](NeutralCost.v) computes a pair of an expansion count
and a residual word for every row, in chronological order.

1. Give assumption i the summary (0,[i]).
2. For a definition, summarize its body and increment the count.
3. To summarize a word, add row counts from the left until a row
   returns a nonempty residual. Concatenate that residual and
   the remaining word as it stands. Stop immediately.

For example, number the following four rows in chronological order.

| Index | Body | Summary |
|---:|---|---|
| 0 | Assumption | (0,[0]) |
| 1 | Empty word | (1,[]) |
| 2 | [1,0,1] | (2,[0,1]) |
| 3 | [2,1,0] | (3,[0,1,1,0]) |

The query [3,2] stops after three expansions with [0,1,1,0,2].
The final 2 survives untouched. [NeutralCases](NeutralCases.v)
checks the actual declaration and local query, insufficient fuel,
returned syntax, rechecking and conversion. A separate raw control
shows the same effect on Ω at fixed fuel.

[NeutralRun](NeutralRun.v) gives an equation at every positive
fuel and both policies. With r nonempty, the method needs strictly
more than d rounds. Required method fuel is 2 for d=0 and 3 for
d>0. With r empty, the remaining evaluation uses the local core
with the adjustment given in [ComposeImage](ComposeImage.v).

## The exact price of an unevaluated suffix

The graph size B charges one per selected declaration, one per
occurrence in each forwarding body and one per occurrence in the
query. It excludes the representation of names, types and the local
program. Write L for the length of the **whole** residual, including
the first assumption. Define P by the earlier
[forwarding recurrence](ComposeOpt.v).

    P(0) = 0
    P(n+1) = max over i=0..n of i · (1 + P(n−i))

For L≥1 and B≥L+1, the greatest possible d is **P(B−1−L)**.
[NeutralFrontier.frontier](NeutralFrontier.v) gives both the bound
and an admitted witness of exactly that size for every arrow domain.
The witness may repeat one assumption throughout the residual.
For L=0 the ordinary forwarding maximum P(B) is already attainable.

The proof uses two different ways of accounting for calls.

* Replace every assumption by the identity. [NeutralBound.conservation](NeutralBound.v)
  proves that the resulting full cost equals d plus the full cost
  of the residual under the same replacement. This is a relation
  between numerical costs. It does not justify executing the replaced
  table in place of the original.
* [NeutralBoundPeak.stopped](NeutralBoundPeak.v) reserves two units
  for a terminal row and its use. [NeutralLength.compression](NeutralLength.v)
  trims every word at its first stopped call, including words in
  definitions. The resulting graph has the same d and first terminal.
  It saves at least L−1 occurrences. Apply the two-unit bound to this
  compressed graph. For equality append a fresh terminal and L calls
  to it after an optimal forwarding computation. The first call
  protects all the rest, by [NeutralLengthExact](NeutralLengthExact.v).

A shared definition explains why full cost and syntax size must be
kept distinct. Take bodies [], [0,0], assumption and query [1,1,2,1].
The budget is 9. The residual [2,1] has length 2 and hypothetical
full cost 4. The query executes 6 expansions, attaining P(6).
Subtracting 4 instead of 2 from the available syntax would predict
an invalid bound of P(4)=3.

## The first disagreement between normal and eager evaluation

[NeutralFrontier.threshold](NeutralFrontier.v) proves that at
residual length L≥1 a switch is possible within budget B exactly
when **B≥42+L**. Here a switch means that public normal evaluation
has no successful fuel while the eager method succeeds. This holds
for every domain and every local program satisfying the theorem's
scope and slot conditions. The declarations are admitted. The
threshold theorem does not require the particular call to type check.

P(40)=96,596 is below the normal limit of 100,000 rounds. P(41)=128,340
exceeds that limit and fits the eager limit of 1,000,000. At L=1
the [size-43 witness](NeutralBoundSharp.v) also passes the actual
call check and declaration checks at fuel 2. The eager method returns
the neutral application at fuel 3. A further L−1 occurrences give
the general witness. These limits belong to the pinned implementation.

## Reproduction and scope

* `node neutral-summary.mjs` compares cached summaries to direct
  substitution on 971 tables and 78,849 inputs. It found 48,715
  neutral results, including 35,786 with an unexpanded definition.
* `node neutral-length.mjs` exhausts the 2,011,629 well-scoped graph
  and query pairs through total size ten. All 56 feasible size and
  length cells match the formulas. It also tests 1,177 constructed
  witnesses through size 48 and 36 longer or boundary examples.
  These are finite semantic models.
* [neutral_cases.py](neutral_cases.py) compiles and recursively
  checks 437 generated examples importing LeanPort directly. All
  23 ordered bottom-painted arrow shapes through five leaves occur.
  [The paired summaries](neutral_examples.txt) record equal object
  hashes and distinct kernel logs. The general results use the
  separate [indexed replay](REPLAY.md).

The next step is to infer the smallest mixed prior and the domain
from syntax. A suitable approach is to recognize an old assumption
as a childless vertex during dependency discovery only. Keep the
original first-visible row for execution, preserve future-name
checks and use the original declaration for its admission price.
