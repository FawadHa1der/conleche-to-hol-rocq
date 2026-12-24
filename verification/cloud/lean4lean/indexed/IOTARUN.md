# Running arrow programs through generated singleton eliminators

An arbitrary finite stack of these recursor applications preserves both
weak-head halting and the exact set of possible public LeanPort outputs
of an [open labelled program](MACHINE.md). The order of the applications
can change the least fuel needed. This extends the computation result to
a specific family of active heads outside the [passive gate](HEAD.md).

## What the machine evaluates

[IotaRun](IotaRun.v) prepends the [Direct singleton block](../next/Singleton.v)
to an arbitrary environment. Write ⊥ for `Π X : Prop, X` and T for
`⊥ → ⊥`. The generated recursor takes a motive, minor, index and major.
Each layer gives it one more argument, the program e.

```
M            = λ i : Prop, λ t : B i, T → T
m            = λ P : Prop, λ x : T, x
delay 0      = C ⊥
delay (n+1)  = (λ v : B ⊥, v) (delay n)
layer n e    = rec.{0} M m ⊥ (delay n) e
stack [] e   = e
stack (n::ns) e = layer n (stack ns e)
```

The major itself needs n + 2 units of depth to return the constructor.
At depth 3 + f, `core_frame` gives the core result for e at f if n ≤ f
and `Decline OutOfFuel` otherwise. Below 3 it always declines. The three
calls dispatch the recursor, contract the generated right-hand side, and
apply the minor to the constructor field and trailing argument. Computing
the major and continuing down the branch reuse the same predecessor depth.

[IotaRunCost](IotaRunCost.v) makes this sharing precise. If the core
returns a fixed result exactly from depth r onward and declines below it
with `OutOfFuel`, the new threshold is

```
cost [] r      = r
cost (n::ns) r = 3 + max n (cost ns r).
```

For any supported `ArrowMachine.program g e`, `public_stack` establishes
a stronger pointwise formula without assuming a threshold for e.
At every fuel f with the installed environment, universe parameters and
local context held fixed,

```
whnf f (stack ns e) =
  if cost ns 0 ≤ f then whnf (f − 3 * length ns) e
  else Decline OutOfFuel.
```

This use of iota consumes recursive depth inside the first outer round.
The 100,000-round limit on [transparent identity chains](HEAD.md) places
no bound on the number of these layers when fuel may grow.

## Executable and declarative scope

In [IotaRunImage](IotaRunImage.v), let `slots g k` give local assumptions
for the free variables, `Arrows.scoped k t` bound their indices, and
`reads ps k p q` supply readable leaves. Individual binders may carry
different arrow trees.

* `stack_image` characterizes every public output at some fuel as
  `emit p u` for a reachable labelled weak-head reduct u with weak-head
  normal erasure. `stack_halting` equates success at some fuel with
  `wh_halts (forget t)`. Theorem `admitted` takes the actual environment
  returned by a successful Direct `admit_inductive`.
* `stack_projection` characterizes the **readings** of those outputs by
  `VWHRedS` and `VWHNF` from the **unwrapped** `labelled q t`.
  It leaves open a reduction derivation from the wrapped reading itself.
* For `point = λ x : ⊥, x`, the exact public threshold is `cost ns 1`.
  Delays [4, 0] need 7 and [0, 4] need 10. The checked examples also
  compute a successful Direct admission at fuel 2 and successful
  `check_defeq` calls against point at fuel 12 for both orders.
* Replacing the index ⊥ by T while keeping the major `C ⊥` exposes an
  important failure. Public `whnf 4` returns point and `defeq 10`
  accepts true. Both `infer 10` and `check_defeq 10` reject with
  `TypeMismatch`.

[IotaRunTyped](IotaRunTyped.v) proves two distinct typing results.

1. Given a well-formed declarative history with injectivity, matching
   name availability and successful Direct admission, `admitted_stack`
   reconstructs a sound extended history. For every stack around point
   it gives both the public fuel formula and a declarative equation at
   T between the actual readings. The proof types the delayed major,
   motive and minor from the Direct signatures and uses proof
   irrelevance at T. It does not require a termination argument for
   arbitrary well-typed terms.
2. `labelled_stack` separately assumes a well-formed environment with
   the Direct signatures and the [identity test](GenericProgram.v).
   In a valid context with proof slots and readable proposition leaves,
   wrapped and bare scoped programs read as definitionally equal at
   every requested arrow tree. The argument transports through T.
   This identity test implies universal programming, which the sound
   history in the first result excludes. No inference or admission
   success for arbitrary arrow programs follows.

A next step is to extend the one-dispatch [via_constructor](TypedIotaRuns.v)
argument to a **nested** sequence with varying motives and typed trailing
arguments. Use [tail](TypedIotaBridge.v) at each layer instead of relying
on proof irrelevance at T. Derive the joint fuel condition when a major
can itself take several outer rounds before exposing a constructor.

`full_port_complete=false` and `proof_acceptance=false`.
