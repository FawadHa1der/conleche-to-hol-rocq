# An exact fuel-preserving test for universe zero

An admission experiment stalled on a theorem with many nested
products. The sort of each product introduces a right-nested
`imax`. Checking that the declaration is a proposition compares
the resulting universe with zero. The list normalizer distributes
over nested `imax`, so a small expression can cause repeated work
even if its normal form is empty.

[ZeroFuel.exact](ZeroFuel.v) proves, for **every concrete level u
and fuel f**, that the direct test `quick f u` returns exactly
`level_equiv f u LZero`. This is equality of the complete result,
including acceptance with either Boolean, rejection of metavariables,
and exhaustion. The proof uses the actual LeanPort definitions.

## A linear input with exponentially many output entries

Let T(0) = 0 and T(n+1) = imax(1,T(n)). Normalize

    1 + imax(0,T(n))

at fuel n + 2. [ZeroFuel.exponential](ZeroFuel.v) proves that
the exact returned list contains **2ⁿ copies of the same constant
atom**. At the same fuel the direct zero test returns false without
materializing that list. Both comparisons exhaust fuel below n + 2.
The reason is visible in the executable normalization rule

    imax(a, imax(v,w))  ↦  max(imax(a,w), imax(v,w))

which duplicates the right spine. At offset zero, both branches in
this example return empty lists instead. `empty_chain` proves the
empty result and its threshold. List length is a formal result.
The proof makes no claim about wall time or the implementation of
sharing in a particular runtime.

## How the direct test works

First test for metavariables, including under guards that will be
zero. Then track two pieces of information.

1. `zero` decides whether the level is identically zero. A maximum
   needs two zero arguments. An `imax` needs just its right argument
   to be zero. This alone would miss the executor's fuel behavior.
2. `cost` computes the minimum fuel for normalization. The helper
   `right_cost b n` gives the cost of imax(a,b) when a costs n.
   The hard case is b = imax(v,w). The original normalizer recursively
   uses w twice. Its two costs have maximum
   `right_cost w (max n (cost v))` by monotonicity. Thus the helper
   can descend into w just once. The final cost adds one.

[ZeroFuel.normal](ZeroFuel.v) relates this calculation to
`normalize_aux` for every path and initial offset on meta-free inputs.
It observes whether the output list is empty and retains the
failure mode. Comparison with zero needs exactly this information.

## Admission and deeper tests

[ZeroFuel.same_prop, same_admit and same_batch](ZeroFuel.v) lift
the replacement through `check_proposition`, `admit` and
`check_declarations`. They quantify over arbitrary executable
environments, inputs and fuel. Only the proposition test in the
theorem path changes. The result is an alternative research
implementation. The pinned checker and other normalization calls
are unchanged. Equality to the checker carries no new certification
of the declarations that checker accepts.

After the direct VM tests at large binder depths were interrupted,
[DeepTrial](tests/DeepTrial.v) used this equivalence to test the
[earlier prediction](CORRESPONDENCE.md). It checked 240 further
cases at the predicted minimum fuel and one below, through 140
intervening binders. All 480 outcomes matched. Its finite
`depth_140` example restates five outcomes using the original public
operation, then rewrites with `same_admit` before computation. The
fuel prediction for all binder counts is still open.

The two [zero-test replays](REPLAY.md) start directly from the arity
baseline. They check the general equivalence and the exponential
example independently of the cumulative rank proof. The VM trials
are separate from both archives.
