# Which named calls preserve a universal computation?

Consider an arbitrary scoped arrow program t with annotations at
individual binders. Its variables occupy assumption slots. A word w
of calls surrounds t, outermost call first. Use either of the two
[admitted tables](SPINES.md). I is an identity. M and O discard
their arguments and return the identity on a fixed tree B. The two
tables give M different domains.

## Two independent limits

Count the initial I symbols and include the next symbol if present.
Call this count h. For example IIMIII has h = 3. The trailing III
never runs. At positive public fuel f+1 and for **nonempty** w,
[WordFlow.public](WordFlow.v) gives this exact rule for LeanPort
`whnf` in normal mode.

1. If h ≥ `normal_whnf_rounds` or f < min(2, h), return
   `Decline OutOfFuel`.
2. If the word contains an eraser, return the identity on B.
3. Otherwise return exactly `whnf` on the local program at fuel f
   in the same context and table.

Public fuel zero always declines. The empty word runs the local
program directly. The general equation assumes a supported program.
[WordTrace](WordTrace.v) obtains support from readable labels.

The first step unfolds a name. The next round can substitute its
argument and unfold the next name together. The evaluator resets the
depth budget each round. Thus the round count grows with the number
of executed names, while the loss of depth fuel for a successful
forwarding chain stays at one. The depth test in step 1 still
matters. For example even an identity seed that succeeds locally at
fuel one cannot pass through two identities at public fuel two.

## Results for every fuel budget taken together

[WordImage](WordImage.v) proves a dichotomy for each call. It either
returns an expression or exhausts fuel. [WordTrace.image](WordTrace.v)
characterizes every possible returned expression across all fuel
budgets, retaining the labels on the residual. Write **fits** for
h < `normal_whnf_rounds` and **live** for a word of identities only.

| Word | Possible observation at some fuel |
|---|---|
| Exceeds the round limit | None, even on an identity seed |
| Fits and erases | The fixed identity, even on a divergent seed |
| Fits and is live | Exactly the translations of reachable labelled weak-head normal forms |

For the last row, eventual success is equivalent to weak-head
halting of the erased program. A path of n ordinary weak-head steps
to normal form suffices for success at every public fuel ≥ n+3.
That bound counts depth conservatively since one round can perform
many substitutions. The proof uses [ArrowMachine](ArrowMachine.v)
and applies to open programs. It does not require a typing
derivation for the observed program.

## A test that detects a vacuous observation

[WordScott.classification](WordScott.v) allows an arbitrary
assignment of arrow annotations to each closed program, requiring
only that erasure recovers the original term. Fix a readable leaf
interpretation, a word, a table and a closed candidate d. Use
eventual successful public reduction as the observation everywhere
in the Scott diagonal test, including both branches.

* If the word fits and is live, **no** such d answers every test.
  The observations reproduce erased halting, so a candidate would
  contradict `Scott.no_decider`.
* Otherwise **every** closed d answers the test. With a round
  overflow all observations fail. With a reachable eraser all
  observations succeed. Both cases lose the distinction between
  the branches. The test then has no power to identify a decider.

This concerns classifiers expressed as closed terms in the stated
test. It does not assert undecidability of a single bounded checker
call. Both tables are reached by successful declaration admission.
They provide a concrete reduction context. Arbitrary seeds here
need only be scoped. The conditional typing argument in
[One value, many types](../arrows/README.md) still requires its
selector hypothesis. These tables do not establish it.

## Controls and next work

`node wordtrace.mjs --check` compares a closure evaluator with
simultaneous substitution. The run used 482 scoped terms through
five nodes with two labels and two slots, 40 short words, and
additional targeted examples. Of 309,632 observations, 220,862
succeeded. At fuel 64 the self-application loop still timed out.
M discarding that loop returned its identity at fuel 2. Putting I
outside M raised the threshold to 3. Another 36 JavaScript tests
probe both normal and eager round limits. The theorem above is
for normal mode.

`node wordtrace.mjs --emit` generates 144 finite Rocq examples that
first admit the declarations and make 1,152 expression or timeout
checks at fuels 0 through 7. These tests are separate from the
[paired recursive proof checks](REPLAY.md).

The next generalization is to replace the three fixed names with
a list of lookup witnesses in an admitted extension. The proof must
supply the native reduction guard and unfolding policy at each
executed head. Test a hidden identity before an eraser. It can stop
the execution before the eraser becomes visible.

`full_port_complete=false` and `proof_acceptance=false`.
