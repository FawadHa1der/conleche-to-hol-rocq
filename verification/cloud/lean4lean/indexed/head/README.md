# Can a cyclic forwarding table answer immediately?

Yes. Suppose the first visible body of a sends its argument through
the word [b,a,c], where b is an assumption and c is missing. Applied
to x, a expands once, then returns b(a(c(x))). The recursive call
and the missing name remain untouched. A different cycle, with
a forwarding to [b,c] and b to [a,c,c], never exposes x or reaches c.
Every two steps add three pending calls. Waiting for the whole word
to repeat would miss the loop.

[HeadDecision.exact](HeadDecision.v) proves a total decision procedure
for this **forwarding phase** on arbitrary LeanPort environments.
There is no bound on the number of expansions in the question.
The procedure handles first-hit shadowing, missing names, recursive
bodies and arbitrary ignored suffixes. It imports LeanPort directly.

| Result of [decide](HeadDecide.v) | Meaning |
|---|---|
| None | Every finite expansion budget runs out |
| Some (ds,[]) | The original argument is exposed after the expansions ds |
| Some (ds,n::t), n absent | Lookup fails if the evaluator can reach n |
| Some (ds,n::t), n an assumption | n holds the entire untouched remainder t |
| Some (ds,n::t), unsupported n | Forwarding ends at a declaration requiring the actual checker |

A recognized forwarder is a monomorphic definition with a lambda
whose body applies a word of monomorphic named calls to variable
zero. A terminal is a bodyless monomorphic assumption. Types, hints,
binder names, binder information and binder annotations can differ.
This is a raw execution result. It gives no certificate of admission
or typing for arbitrary cyclic tables.

## Why a finite stack suffices

Process the head before the tail. When a forwarder is reached, push
its name while computing its body. Pop it **before** continuing with
the caller's tail. If the body stops, append that untouched tail to
the residual. Names that have finished may be used again. For example
[a,a] with a forwarding to [b,b] and b the identity takes six steps
and exposes the argument. A global visited set gives a wrong answer.

[HeadDecide.active](HeadDecide.v) records for each active n a
nonempty expansion from [n] to the current word followed by some
suffix. Seeing n again therefore gives a path from [n] to n::t.
[HeadPump.pump](HeadPump.v) iterates this path with an arbitrary
pending suffix. The repetitions witness exhaustion of **every**
finite budget. The suffix t need never be empty.

Every push of a new name is a distinct key of the actual old table.
The table length bounds nesting. The recursive walk on the tail
uses structural descent. This decides the problem without a guessed
timeout. It does not give a linear time bound. For instance, the
finite result contains a list of all expanded names, which may be
exponentially long in the input graph.

[HeadDecision.finite_iff, infinite_iff and no_finish](HeadDecision.v)
prove the converses. For a finite result, preserving just the decoded
instructions along ds and the first residual name preserves the
entire result. [HeadScan.replay](HeadScan.v) has the analogous
property at each finite budget, including for divergent inputs.

## Connection to LeanPort

The executable [scan](HeadScan.v) follows expanded words directly
for a specified number of rounds. Its None means **inconclusive**,
when the word is exhausted or the next instruction is outside the
grammar. This differs from None in decide. [HeadResult.finite](HeadResult.v)
relates the two at every budget, including equality at the cutoff.

Let d be the length of ds, R the normal round limit, and x a
supported argument for which the separate native hook cannot fire.
The hook condition holds for every nonconstant expression, including
local lambda programs. [HeadDecision.outcome](HeadDecision.v) and
[HeadResult.public](HeadResult.v) give the following public behavior.

* Infinite expansion or d≥R always gives OutOfFuel.
* A reached terminal or missing name needs fuel 2 for d=0 and 3
  otherwise. Smaller fuel gives OutOfFuel. With sufficient fuel the
  terminal returns the complete residual applied to x. A reached
  missing name gives Reject UnknownConstant.
* If the argument is exposed or the instruction is unsupported,
  evaluation can continue. At fuel at least three,
  [HeadResult.resume_public](HeadResult.v) gives the exact remaining
  R−d rounds, including the pending beta step when d is positive.
  [HeadDecision.methods](HeadDecision.v) covers both reduction modes.

These results distinguish infinite forwarding from a finite prefix
too large for the implementation. They do not decide termination
of an arbitrary lambda program after exposure. The finite answer
outside the grammar makes no claim that the final name is neutral.

[HeadCases](HeadCases.v) checks both cycles, repeated calls, shadowing,
a missing name after two expansions and the precise failure of two
tempting generalizations. A bare constant at a native callback can
give UnsupportedExpression. An unsupported literal can fail public
preflight even beneath an assumption. An early control expected a
loose variable to be returned in an empty context. The actual
unsupported forwarding body reduces to that variable and LeanPort
correctly reports Reject LooseBoundVariable.

## Reproduce

From `verification/cloud/lean4lean` with the same pinned toolchains
and linked parent trees as [the indexed replay](../REPLAY.md)

```sh
node indexed/head/cycles.mjs
python3 -B indexed/head/audit.py
source /tmp/sid/env
export TMPDIR=/dev/shm
python3 -B indexed/head/audit.py --build /dev/shm/lean4lean-linked-v1 /dev/shm/front-fresh
```

The second installation uses `/tmp/toolchain-v1/env`, the linked
reproduction parent and another fresh directory. The plain review
checks the [paired archive](pair.json.xz) against its digest, current
sources, proof inventory and kernel transcripts. The build additionally
checks the local parent and recompiles before recursive replay.

Both runs closed all 74 queries in nine source modules and passed
recursive checking over 179 libraries, including six LeanPort modules
and no Joint modules. The four unsafe assumption categories were
empty. The indices list contains eq_true, eq_dep and eq. Proof object
hashes matched, with different parent and kernel transcript hashes.
These direct checks are separate from the cumulative indexed totals.

The independent [JavaScript model](cycles.mjs) tested 511,014
queries on 24,334 small tables against direct bounded rewriting.
It compared 2,444,234 capped runs. It classified 126,653 cases as
infinite, including 105,180 with growing words. It also tested
31,652 exposures, 315,035 missing heads, 18,837 terminals and
18,837 outside cases. These finite experiments test the model.
The unbounded claims above come from the Rocq proofs.
