# Reducing the wrapped program itself

[WrappedRunImage.admitted](WrappedRunImage.v) proves both directions
of the executable correspondence starting at the reading of the
**whole** program. The scoped term can have arbitrary finite arrow-tree
annotations, open variables in assumption slots, and an arbitrary
finite stack of the generated Direct wrappers from [IOTARUN](IOTARUN.md).
The leaf annotation map must read at the ambient depth. Direct
admission must succeed for the actual initial environment.

Write X for that reading. There is public fuel returning an output
that reads as Y iff LeanPort's VWHRedS relates X to Y and Y satisfies
VWHNF for the concrete [Direct pattern](WrappedRunPattern.v).
The operational equivalence requires no typing of X. The new
derivation includes each forced computation in a major and the use
of each iota rule.

## Steps versus fuel

For delays n₁ through nₖ the exact length of any such normalizing
derivation is

    erased weak-head contractions + Σ (nᵢ + 3).

Each wrapper contributes the delay contractions, one iota step and
two more beta steps. [lengths](WrappedRunImage.v) is an equivalence
about counted paths. [public_bound](WrappedRunImage.v) converts a
normal path with n erased contractions to a sufficient public fuel
of `cost ns (n+2)`. The public checker batches beta steps and shares
depth with nested major evaluation. Reordering delays preserves the
sum but can change the execution threshold.

[WrappedRunSound.install](WrappedRunSound.v) starts with a certified chunk
history before admission. It produces a certified extension and,
for every typing of the input in a well-formed declarative context,
an equation at that same type. Its
[preservation lemma](WrappedRunSound.v) handles every finite path of
that pattern relation in the supported history, including arbitrary
terms outside the image of the compiler. This leaves the distinction
in [the original article](../arrows/README.md) intact. Universal
computational behavior of the erased terms does not supply a typing
for every labelled source in such a history.

## Two obstructions to stronger claims

1. The Direct equation stored in the declarative history has a
   lambda-abstracted left side. [obstruction](WrappedRunPattern.v)
   proves that any environment containing it fails LeanPort's bundled
   PatternParams requirement. The concrete pattern matches the
   saturated call. Its use above rests on a direct preservation
   proof, without assuming the bundled property.
2. For general readable inputs, successful public WHNF can return
   a term with active steps remaining. [WrappedRunPlan.public](WrappedRunPlan.v)
   recovers a path to the output with Direct and transparent rules
   in certified chunks
   with assumption slots, `entries ds Direct`, `core_structure ds owner = false`
   and the earlier Direct-only active lookup condition `only ds`.
   Its [criterion](WrappedRunPlan.v) characterizes active normality
   logically in terms of the head and demanded majors. [WrappedRunStuck](WrappedRunStuck.v)
   supplies an admitted, typed example for every delay n. The major
   is a neutral variable wrapped in n identities. The public evaluator
   spends depth normalizing it internally and, finding no constructor,
   returns the unchanged input at every fuel from n+2. The active
   relation takes n forced steps. [WrappedRunChecks.delayed](WrappedRunChecks.v)
   proves that the returned term is actively normal exactly at n = 0.
   The same file proves active normality for the earlier positive
   dependent family at every depth.

The [mixed-history result](MIXED.md) handles a wider set of executable
recursors. It obtains an empty-pattern normal form and a typed equation.
A path for a joint active relation including the dual block and
transparent definitions remains open.

[Verification and safety summaries](REPLAY.md). Both acceptance flags remain false.
