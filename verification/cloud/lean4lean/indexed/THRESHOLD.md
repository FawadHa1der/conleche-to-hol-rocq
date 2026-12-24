# Exact admission fuel under arbitrarily many binders

An extra alias can save a unit of checker fuel. With two unused binders
and three identity wrappers, a theorem needs fuel 9 when it names its
result directly and 8 when it uses one alias. The effect holds at **every
binder depth and every positive wrapper count** for the matching index.

[BinderFuelResult.admission](BinderFuelResult.v) proves the complete
result of LeanPort's public `admit` for this family. The proof covers
all natural numbers of binders, wrappers and fuel units. It also gives
the first fuel at which the crossed index reaches `Reject TypeMismatch`.
[BinderFuelHistory.full_run](BinderFuelHistory.v) gives the same result
for a stream starting from the empty environment.

## Which inputs are covered?

The environment is [BodyConvertedChecks.env](BodyConvertedChecks.v).
Its certified history has nine steps. The new theorem uses the fresh
name from [BodyChecks](BodyChecks.v) and the universe parameter
`u = LParam alpha`. Write `B` for the indexed family in
[LimitGate](LimitGate.v). Its two selectors take a type and two values
of that type. Selector 1 returns the first value and selector 0 the second.

* `ok = true` selects the domain `D = B (selector u 1)`, called `pbody`.
  The crossed control `ok = false` takes `D = B (selector u 0)`.
* The body binds `x : D`, then `k` unused variables of type `Prop`, and
  returns `x` at de Bruijn index `k`. Its inferred product ends in `D`.
* The submitted product has the same domains. Its result is `j` nested
  applications of the identity on `Prop` to the selected route below.
  Every route ends at selector 1, even in the crossed control.

| Route | Count d | Result before wrapping | Unfolding path |
| --- | ---: | --- | --- |
| `Direct` | 0 | `pbody` | Already exposed |
| `ViaP` | 1 | `p u` | `p u → pbody` |
| `ViaQ` | 2 | `q` | `q → p u → pbody` |
| `ViaR` | 3 | `r` | `r → q → p u → pbody` |

The four routes use the same environment. Changing the route changes
the submitted result type while leaving all declarations in place.

## First decisive fuel

Let `T` be the threshold. Each row gives the least fuel that returns a
verdict. The table is a case expansion of
[BinderFuelResult.threshold](BinderFuelResult.v).

| Index | Route | Wrappers | T |
| --- | --- | --- | --- |
| Matching | Direct | j = 0 | max(2, k + 1) |
| Matching | Direct | j ≥ 1 | k + j + 4 |
| Matching | ViaP or ViaQ | any | k + max(4, j + 3) |
| Matching | ViaR | any | k + max(5, j + 3) |
| Crossed | Direct | any | k + max(7, j + 4) |
| Crossed | ViaP, ViaQ or ViaR | any | k + max(7, j + 3) |

Below `T` the result is always `Decline OutOfFuel`. From `T` onward the
matching input returns `Accept` with precisely the submitted theorem
entry prepended to `env`. The crossed input returns `Reject TypeMismatch`.
The lemmas `accepted_iff` and `rejected_iff` also identify the only
possible output environment or rejection reason.

For example, at `k = 2, j = 3`, the matching direct route and the
crossed one-alias route both need 9. At that fuel the first accepts
and the second rejects. The matching one-alias and two-alias routes
accept already at 8. On crossed inputs an alias starts saving fuel at
**four** wrappers. With zero wrappers on a matching input the direct
route wins because the types coincide.

## How the proof obtains the bound

1. [BinderFuel.reduce](BinderFuel.v) proves scope, supported syntax and
   the grades of the header and body. At fuel at least two the header
   passes and inference returns the stated type. The header universe
   is `imax(0, tower k)`, where `tower 0 = 0` and
   `tower (k+1) = imax(1, tower k)`. Using
   [ZeroFuel.exact](ZeroFuel.v), `proposition` shows that the public
   proposition check then succeeds exactly when `k + 1 ≤ f`. Admission
   therefore needs at least `max(2, k + 1)` before the final comparison
   can decide the result.
2. [BinderFuelBase.hard_compare](BinderFuelBase.v) analyzes the result
   expressions in any executable context when the two types differ
   syntactically. Exposing the wrapped head takes `j + 2` on the direct
   application and `j + 1` on a bare alias. The subsequent lazy unfolding
   and comparison need `max(2, d)` for a match or 5 for a crossed index.
   Both calls receive the same remaining fuel. The base comparison thus
   requires one plus the **maximum** of these costs. Replacing an
   application by a bare constant saves fuel when head exposure sets
   that maximum.
3. [BinderFuelPi.hard_total](BinderFuelPi.v) proves that each of the
   `k + 1` enclosing products costs one further unit. A difference at
   the endpoint rules out an alpha shortcut at every enclosing product.
   The common domains compare immediately with positive fuel.
4. [BinderFuelResult.admission](BinderFuelResult.v) joins the preliminary
   checks and comparison, including the identical-type case below.
   `alias_gain` and `separation` derive the savings and exhibit a fuel
   at which the matching alias routes succeed while Direct exhausts.
5. [BinderFuelHistory](BinderFuelHistory.v) proves `full_run` by splitting
   the trial into the original `BodyChecks.test f`, two further alias
   declarations and the theorem. All plain actions use fuel `f`. The two
   generated inductive actions retain their original fuel 2. A separate
   declarative argument uses typed alias unfolding, beta for each
   identity and product congruence under the binders. `header_path` and
   `declarative` then give the body its submitted type. For every matching
   input, `history_of_returned` constructs a certified ten-step history,
   the block decomposition, a successful rebuild, correspondence and
   [the project's soundness predicate](SingletonBridge.v).
   `checked_run` applies this evidence to every successful trial.

### Where the alpha shortcut runs out

For identical types the checker tries a bounded structural comparison
before descending. [BinderFuelPi](BinderFuelPi.v) counts exactly
`19 + 2k` nodes in the whole type and `9 + 2k` after the outer binder.
The 256-node budget covers the whole type through `k = 118` and the
inner product through `k = 123`. Each recursive comparison gets a fresh
alpha budget. By `reflexive_total`, comparing the whole type with itself
takes fuel 1 through 118, fuel 2 from 119 through 123, then
`2 + (k − 123)`. This always fits within the preliminary admission bound.

At depth 140 the identical types need 19 units for comparison and 141
for admission. With three wrappers the direct matching case needs 147,
the matching one-alias case 146 and its crossed control 147.

## Predicting a complete run

[ConvertFamily.classify and decision](ConvertFamily.v) use a separate
static conversion pass. One structural sweep suffices here because it
closes the bare alias chain, contracts the nested identity applications
and traverses the surrounding products. At every positive sweep budget
the forecast returns the proposed output on the matching index and
`None` on the crossed index.

[ConvertExact.exact_at](ConvertExact.v) combines that prediction with
the public fuel theorem. For this stream and any positive sweep budget,
execution accepts a given output exactly when preflight predicts that
output **and** `f ≥ T`. By `realizable`, predicting an output is equivalent
to some choice of plain-action fuel accepting it. The threshold itself
witnesses that choice. `ten_steps` certifies execution there using the
general conversion argument in `ConvertFamily.positive`. The direct
history proof above uses the concrete typed path independently.

## Evidence and limits

The [earlier admission report](CORRESPONDENCE.md#an-admission-experiment-under-binders)
recorded 10,800 public calls in [BodyTrial](tests/BodyTrial.v).
[DeepTrial](tests/DeepTrial.v) checked 480 further outcomes through
depth 140 using the [proved zero-test replacement](ZERO.md). Those
reports describe the fuel formula as open at that checkpoint. The five
modules above prove it by reasoning about the original checker, without
importing either finite trial. Their 51 named assumption checks report
`Closed under the global context`.

Fuel measures the checker's recursion budget. It gives no elapsed-time
bound. The theorem fixes the environment, alias paths, identity wrappers
and body shape. A rejection states the executable result. It supplies
no general declarative non-convertibility theorem. One-sweep completeness
and the exact threshold here apply only to this family. Both
`full_port_complete=false` and `proof_acceptance=false` remain in force.
