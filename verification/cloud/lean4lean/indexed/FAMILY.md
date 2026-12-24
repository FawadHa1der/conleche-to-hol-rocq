# Why the generated Direct branch can use the constructor field

In every [certified chunk stream](PrefixMatchStream.v) containing the
generated Direct recursor, typing a saturated constructor call forces
the supplied index to agree with the field stored in the constructor.
The statement covers arbitrary well-formed open contexts and arbitrary
universe budgets. Indices and local types can themselves mention the
family, constructor, recursor, opaques and previous declarations.

Write B for the family from propositions to propositions, C for its
constructor and F for the generated recursor. In a well-formed context,
[FamilyStream.computes](FamilyStream.v) proves

    F M m i (C p) : T
    ──────────────────────────────────────────────
    i ≡ p : Prop       F M m i (C p) ≡ m p : T

Only the source typing is needed. In particular, the hypotheses omit
separate typings of the indices, syntactic comparisons between i and p,
and the purity checks of the [earlier argument](OPENIOTA.md).
The stream hypotheses are `chunks ds`, `certified ds tr E` and
`entries ds Direct`. They refer to the actual executable environment ds,
its decoded history tr and its declarative interpretation E.

## The missing cancellation law

[TypedIotaExact.cancellation_iff](TypedIotaExact.v) reduced the problem
to cancelling B in the equality of B p and B i. Replacing B by a
function returning an arrow exposes the index as a product domain.
That interpretation also changes B **inside** p and i. The following
proof avoids a syntactic purity restriction by interpreting fresh
constants as local variables and substituting the constants back.

1. [FamilyHead](FamilyHead.v) calls a head f rigid if
   `f x ≡ f y : Sort u` entails typed equality of x and y at some type.
   Variable heads in the empty theory have this property by
   [neutral inversion](../dependent/StratNeutral.v), using the
   established injectivity theorem and LeanPort's confluence proof.
   Restricting the conclusion of the application to a sort matters.
   Equal proofs can have different arguments.
2. When adding a fresh constant, collect the finitely many level
   instances and equivalences used by the telescope and equality
   derivation. Use LeanPort's `ac_forward_ctx_exists` and
   `ac_forward_exists` on their combined list of edges. Replace each
   occurrence of the new name by a variable below the telescope,
   consistently across the entire judgment, including the arguments.
   A fresh head is now a variable. Cancel there and use `ac_lift_back`
   to recover equality of the **original** arguments. For an older
   head the same construction leaves that head unchanged.
3. A transparent definition can instead be unfolded throughout the
   judgment. Inverting both original applications gives argument
   typings. These justify the two unfolding equations needed to
   transport the resulting equality back. This proves rigidity of
   variables and of constants without a defining left-hand side
   throughout any `VEnvPureWF` history.
4. [FamilySchedule](FamilySchedule.v) strengthens this to an invariant
   tracking all variable heads and, once installed, the specific head B.
   It is preserved by [schedules](../dependent/PureMoreSchedule.v),
   including reordered constants, paired definitions and already
   derivable equations. It transfers across equality of declarative
   theories. The [ordinary presentation](IndexedExtension.v) of Direct
   introduces B as a fresh constant, C as another constant, and F as
   a definition. Thus B remains rigid when the recursor is restored.
5. [FamilyBlocks.history_ready](FamilyBlocks.v) reconstructs this
   invariant from the chunk structure, successful scan and actual
   well-formed history. It covers all the scanner's generated block
   cases and its ordinary declarations. The dual rules are derivable
   by proof irrelevance. The proof retains the schedule used in
   [DualPrefix.safe_step](DualPrefix.v). A Direct entry in the
   executable environment locates the decisive step in the history.

The previous equivalence can now be used without an external index
comparison. [FamilyStream.tail](FamilyStream.v) allows a major with
a semantics-preserving path to C p and arbitrary trailing arguments.
It transports the typing to the constructor call before cancelling.
`dispatch_typed` pairs the constructor case with LeanPort's concrete
core reduction at checked levels.

## Two controls in an admitted mixed history

[FamilyNested](FamilyNested.v) proves that the test with constant
motive returning Prop and identity minor, supplied index Bⁿ x and
major C (Bⁿ y), has **some type iff x and y are definitionally equal
at Prop**. The result holds for every n including zero, with no
independent assumption that x or y has a type. Furthermore no motive,
minor or target type makes the crossed top and bottom indices work,
at any common nesting depth.

Concrete checks use the [seven-action stream](BodyChecks.v) with a
generated dual family and an ordinary definition before Direct,
followed by further definitions, a theorem and an opaque declaration.

* Compare `B (X f)` with `B (X (fun x => f x))` in the open eta
  telescope. The beta/delta sweep fails at **every** budget. Public
  checked equality between the call and the returned field accepts at
  fuel 20. The independent declarative proof uses function eta.
* Compare B applied to top with B applied to bottom. Public WHNF
  returns the constructor field at fuel 10. Raw equality with that
  result accepts at fuel 20, while checked equality reports
  `TypeMismatch`. The untypability theorem applies to this history.

These are Rocq proofs and computations. The five modules have 33
named assumption probes. Compile in the order FamilyHead,
FamilySchedule, FamilyBlocks, FamilyStream and FamilyNested.

The cancellation proof covers one type-valued argument of a rigid
head. It does not prove a general correspondence for arbitrary
inductive admission, and raw evaluation still requires a typing
argument for semantic use. A useful next step is to lift the variable
inversion argument to a whole neutral spine with dependent arguments.
Check proof-valued partial applications carefully before applying that
generalization to higher-arity families.

`full_port_complete=false` and `proof_acceptance=false`.
