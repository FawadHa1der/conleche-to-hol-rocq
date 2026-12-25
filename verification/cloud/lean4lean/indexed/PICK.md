# Forwarding graphs with arbitrary LeanPort names

The public request reader now starts with just a list of LeanPort
requests and a fuel budget. It recovers the arrow-tree domain,
chronological names and graph. The proof links the recovered graph
to the exact environment returned by LeanPort and to weak-head
evaluation in that environment.

## What the checker proves

* [PickBatch.exact](PickBatch.v) proves that `automatic f rs=Some env`
  is equivalent to membership in the forwarding grammar together
  with `check_declarations f [] rs=Accept env`. The grammar consists
  of exposed monomorphic definitions of unary functions on one
  common painted arrow tree. Each body is a word of named unary calls
  ending at the bound variable. All referenced positions are within
  the batch. The grammar itself allows duplicates, self calls and
  forward references. LeanPort acceptance eliminates them.
* [PickAdmit.public](PickAdmit.v) identifies the four conditions
  for acceptance of a generated batch with in-range positions.
  Names must be distinct and avoid the reserved primitive list.
  Body references must point strictly backwards. Fuel must meet
  the same threshold as for the consecutive numeric graph. The proof
  derives freshness at the time of insertion. The
  [inference calculation](PickInfer.v) uses the prefix then visible.
* [PickCert.cert](PickCert.v) separately characterizes declarative
  certifiability by distinctness and backward references. The public
  primitive check adds a real restriction. The two equivalences
  require a list of names of the right length. The domain can be
  an arbitrary arrow tree. All leaves are painted with the bottom
  proposition, so the reader uses zero for the erased leaf labels.
* [PickEnd.automatic](PickEnd.v) follows the recovered names and
  graph through public acceptance, actual first-visible lookup,
  certification and [typed execution](PickTyped.v). For any in-range
  word and a successful local check of the call, eventual evaluation
  succeeds exactly when the forwarding rounds fit. It also recovers
  the rechecking and conversion prices, a labelled reduction and
  normal residual for every pattern, and a declarative equality.
  The [counted derivation](PickEquation.v) witnesses one delta and
  beta pair per unfolding. Proof irrelevance precludes interpreting
  this as a general lower bound on equality proofs.

For an already populated mixed table, [PickRead.slice](PickRead.v)
takes a domain and list of selected names. Its equivalence uses
actual `find_decl` results at those names, including any shadowing.
[PickRun.halts](PickRun.v) reflects weak-head halting of the erased
local program exactly when the round budget fits. No global
certification is needed for this operational theorem. The mixed
typed theorem still needs chunks and certification of the
**whole** table. A batch accepted from the empty table supplies
these premises directly.

## A sharper boundary for native callbacks

[PickEnd.rename](PickEnd.v) proves equality of evaluator results at
**every fuel**, in either reduction mode, between two recognized
slices of the same graph. Even the surrounding tables, parameters
and domains may differ. The final argument must be the same scoped
local program with unvalued slots. Its outer constructor cannot be
a bare constant. Every nonempty pending word is itself an application,
so LeanPort's special native hook cannot fire on any forwarding
step. This permits both `Lean.reduceNat` and `Lean.reduceBool` as
actual names. Arbitrary arguments are also safe when every name
avoids both hooks.

A bare constant changes the situation. [PickHook.exact](PickHook.v)
computes the first failing round without expanding the graph.

1. Store the usual full cost and an optional failure offset at each
   declaration, in submission order.
2. A native name has offset zero. For an ordinary name add one to
   its body's failure offset, if present.
3. An empty word has no offset. In a nonempty word only the last
   site receives the bare constant. Add the full costs of all earlier
   sites to that site's offset, if present.

When the offset is k, [failure](PickHook.v) gives precisely
`UnsupportedExpression` if k is below the round limit and the
inner depth fuel f of `checker_mode mode (S f)` reaches min(2,k+1).
Otherwise it gives `OutOfFuel`. With no offset the usual
`ComposeStep.skip` equation remains valid. This describes the
forwarding prefix. The final constant can have its own evaluation
behavior.

[PickTests](PickTests.v) checks two publicly admissible graphs
of equal cost three. Calling the ordinary identity before the
callback in the body gives offset two for the outer call. Reversing
the word puts the callback around an application and removes the
failure. This test does not assume a type for the bare constant.
The local halting theorem and this callback result have different
argument hypotheses.

## Negative controls and next step

[PickOrder](PickOrder.v) proves that reversing two dependent
submissions preserves all final lookups in the raw tables but loses
certification and yields `UnknownConstant` from fuel two onward.
An identity at the reserved name `Nat` is certifiable yet never
publicly accepted. An out-of-range position can alias the default
`NameAnon` and produce an accepted batch whose supplied numeric
graph is invalid. This explains the bound on *all* positions before
any claim about the generated graph.

Run `node pick-hooks.mjs` for a separate finite experiment. Direct
rewriting and the summary agreed on 411,207 budgeted comparisons
over 819 graphs and 17,199 words. There were 2,230 words containing
a visible native name without a failure offset and 2,615 with an
offset behind an ordinary last name. The experiment stops at the
tail and models only the forwarding prefix. The Rocq evidence is
recorded separately in [REPLAY.md](REPLAY.md).

The next admission question is compositional. Given a certified
nonempty prefix, prove a public append theorem for a selected batch
calling earlier entries with the same domain. Include unrelated
declarations, primitive checks and exact prefix freshness. A
pre-existing name must forbid insertion even if the final lookup
would have the intended body. Distinguish lookup preservation from
certification of the newly appended history.

The results concern the pinned LeanPort model. General hostile
selector admission, correspondence with upstream Lean4Lean and
the full-port audit remain open. `full_port_complete=false` and
`proof_acceptance=false`.
