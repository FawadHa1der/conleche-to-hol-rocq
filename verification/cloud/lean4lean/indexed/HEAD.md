# A typed identity chain that exhausts every public fuel

A fixed environment of three accepted definitions suffices. Apply one of
its identities 100,000 times to a closed lambda. LeanPort infers the type
at fuel 2. The result is definitionally equal to the original lambda at
that type. Yet public `whnf` returns `Decline OutOfFuel` at **every** fuel.
Giving the internal loop one more round recovers the lambda at predecessor
depth 2.

The six Rocq modules below explain this separation for the pinned
[LeanPort implementation](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
The bound concerns its normal reduction policy. The proofs quantify over
chain lengths and fuel. They do not depend on running a large test case.

## A fixed environment and two budgets

[RunHeadChecks](RunHeadChecks.v) defines `B = Prop → Prop`,
`leaf = λ X : Prop, X` and a transparent constant `key` with body
`λ x : B, x`. Write `wrap n e` for n nested calls of `key` around e and
`chain n` for `wrap n leaf`. The other two definitions supply a separate
native hook control below. Theorem `installed` proves both a successful
public `check_declarations 4` from the empty environment and a certified
declarative reconstruction. Theorem `chain_typed` gives one reconstruction
for every n, with successful `infer 2` in the empty context and
`VIsDefEq` to `leaf` at the reading of B.

In [RunHeadProgram](RunHeadProgram.v), `budget`, `chain_cost` and `cap`
give the exact cost. With R internal rounds and predecessor depth k the
chain succeeds exactly when **n < R and min(n, 2) ≤ k**. Positive public
fuel f sets k to f − 1 and fixes R at 100,000. Zero public fuel fails.

| Calls n | Rounds required | Least successful public fuel |
| --- | --- | --- |
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 through 99,999 | n + 1 | 3 |
| 100,000 or more | n + 1 | None |

Each call requires one transparent unfolding (delta). The next round
contracts the exposed lambda (beta) and can unfold the next constant.
A final round returns the lambda. Recursive callbacks reuse the same
predecessor depth each round, so only the maximum depth matters.

## Arbitrary arrow trees

Take an open or closed [labelled program](MACHINE.md) t with independently
chosen arrow trees at its binders. Assume `Arrows.scoped k t`, assumption
slots `slots g k` and readable leaves `reads [] k p q`. In the environment
above, `wrap_halting` proves

```
some public fuel accepts wrap n (emit p t)
    ↔ n < 100000 and wh_halts (forget t).
```

`wrap_image` identifies each possible output as `emit p u` for a reachable
labelled u whose erasure is weak-head normal, subject to the same cap.
For positive n below the cap, `wrap_cost` returns the original program's
answer at fuel f − 1 when f is at least 2 for one call or at least 3 for
multiple calls. Smaller fuels decline. The identity may therefore surround
arbitrary computations with only one unit of extra depth once the minimum
is met. At the cap, exhaustion alone cannot distinguish a terminating
program from a divergent one.

These are execution theorems. Applying `key` to arbitrary code does not
supply a derivation that the code has type B. The typed chain specializes
the program to `leaf`. Universal typing at arbitrary result trees still
requires the separate [identity test](GenericProgram.v).

## When does a successful call certify an equation?

[RunHeadDelta](RunHeadDelta.v) lifts the [bare constant equation](PrefixMatchDelta.v)
through an arbitrary argument list, including dependent applications.
A `jump` replaces the head with its universe-instantiated body, preserving
the arguments. A `route` alternates zero or more head beta steps with a
jump whose native hook returns `Accept None`. The final beta segment
exposes a lambda. The round count includes this final segment.

For environments formed from [supported declaration chunks](PrefixMatchStream.v)
with a [certified history](PrefixMatchBridge.v), `route_equal` preserves
readability. In a well-formed semantic context, any typing of the source
gives definitional equality at that same type. Certification includes the
history and injectivity hypotheses. Merely parsing the declarations does
not establish them.

[RunHeadMachine](RunHeadMachine.v) proves the forward execution formula.
`route_cost` assumes `core_nat_ready ds = false`, which `no_nat` derives
from the chunk grammar. For a route of r rounds, there exists a depth D
such that the loop succeeds exactly for R ≥ r and k ≥ D, in **every**
local context. Otherwise it declines with `OutOfFuel`. `public_cost` adds
readability for the public support check. The argument uses the number of
[beta batches](ReadSubWhnf.v), since one callback can contract several
successive lambdas.

[RunHeadReflect](RunHeadReflect.v) proves the converse for readable input
in a certified chunk history. The source depth must be covered by
assumption slots. Every applied constant head reachable by beta and delta
must avoid recursors and quotients (`passive`). Then `lambda_iff` equates
success at some fuel with a route within the round cap. `lambda_transfer`
transfers a successful lambda result to every local context at the tested
fuel and above. For any accepted result, including a neutral,
`public_sound` gives a readable weak-head normal form for `vpat_empty`,
no further head unfolding and an equation at each valid input type.

[RunHeadGate](RunHeadGate.v) provides a computable sufficient test for
passivity. A name filter covers constants in applications and lambda
bodies. Selected declarations must exclude recursors and quotients, and
selected transparent bodies must stay inside the filter. Unrelated
inductive blocks can remain installed. With a readable well-formed
context and a successful `grade core_alpha_eq`, `checked_call` joins
this test to `infer 2`, semantic typing and the equation for every
successful public reduction. The test gives no termination guarantee.

## Three controls

* In the [seven-event history](BodyChecks.v), `mixed_budget` and
  `mixed_typed` follow a theorem through a dependent identity applied to
  two arguments and a specialized definition to a constructor. The gate
  succeeds and public reduction returns `make one` exactly at fuel ≥ 2.
* In that same history, `iota_runs` gives a readable recursor call with
  successful `check_defeq 6` and a lambda result at `whnf 4`.
  `iota_required` rules out **every** beta/delta path to that lambda.
  The executable uses constructor elimination.
* In the three-definition history, a second copy of the identity bears
  the name `Lean.reduceNat`. Applied to a constant naming `leaf`, it
  passes `infer 2` and has the expected semantic equation.
  `hook_failure` gives `OutOfFuel` below 2 and `UnsupportedExpression`
  at every higher fuel. The name-based hook runs before delta.

## Next proof target

Extend the route relation by one [generated singleton iota rule](ExecutableIota.v).
First handle a constructor major with the correct index and prove a typed
equation for its branch and trailing arguments. Then account for recursive
evaluation of the major in the depth bound. Keep the mismatched-index
control in that module, where raw computation succeeds despite a typing
failure. Local definitions and native arithmetic need separate arguments.

The scope remains `full_port_complete=false` and `proof_acceptance=false`.
