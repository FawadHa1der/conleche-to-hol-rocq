(** Actual closed readings ignore every position beyond their finite
    source depth. Combined with U4 and hole irrelevance, this leaves only
    the finite parameter prefix and earlier ordinary fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity OpenSyntaxFacts OpenTyping HoleMono
  BoundInvariant BoundedTelescopeFrames FlatPosMono U4Slots TeleAcc FieldInvariants TelescopeMaskedBounds.
Unset Implicit Arguments.
Module NestedFiniteScope.
Lemma bounded:forall e d,BlockPositivity.bvarBound e<=d->
  HoleMonotonicity.NoBVar(fun _=>False)e->HoleMonotonicity.NoBVar(fun i=>d<=i)e.
Proof.
  induction e;intros d bound closed;cbn[BlockPositivity.bvarBound HoleMonotonicity.NoBVar]in *;try exact I;try contradiction.
  - lia.
  - split;[apply IHe1|apply IHe2];tauto||lia.
  - split;[apply IHe1;[lia|exact(proj1 closed)]|].
    eapply PositivityBoundInvariant.noBVar_mono;[|apply(IHe2(S d));[lia|]].
    + intros[|i]high;[contradiction|cbn[HoleMonotonicity.shiftHole]in high;lia].
    + eapply PositivityBoundInvariant.noBVar_mono;[|exact(proj2 closed)].
      intros i impossible;contradiction.
  - split;[apply IHe1;[lia|exact(proj1 closed)]|].
    eapply PositivityBoundInvariant.noBVar_mono;[|apply(IHe2(S d));[lia|]].
    + intros[|i]high;[contradiction|cbn[HoleMonotonicity.shiftHole]in high;lia].
    + eapply PositivityBoundInvariant.noBVar_mono;[|exact(proj2 closed)].
      intros i impossible;contradiction.
  - split;[apply IHe1;[lia|exact(proj1 closed)]|split;[apply IHe2;[lia|exact(proj1(proj2 closed))]|]].
    eapply PositivityBoundInvariant.noBVar_mono;[|apply(IHe3(S d));[lia|]].
    + intros[|i]high;[contradiction|cbn[HoleMonotonicity.shiftHole]in high;lia].
    + eapply PositivityBoundInvariant.noBVar_mono;[|exact(proj2(proj2 closed))].
      intros i impossible;contradiction.
  - apply IHe;assumption.
Qed.
Lemma reading:forall e d,FlatPositivityMono.Scoped d e->
  HoleMonotonicity.NoBVar(fun i=>d<=i)(OpenTyping.readAt d e).
Proof.
  intros e d[free bound];apply bounded.
  - unfold OpenTyping.readAt;replace d with(0+d)at 2 by lia.
    apply BoundedTelescopeFrames.close_bound;[lia|exact free].
  - apply ConstructorU4Slots.closeN_noFVars.
Qed.
Lemma agreement:forall V b np l kinds(rho rho':nat->V),np<=b->
  TelescopeMaskedBounds.Agree(TelescopeMaskedBounds.ParamPos b np)(ConstructorFieldInvariants.ordOf kinds)l rho rho'->
  HoleMonotonicity.AgreeOff(fun i=>HoleMonotonicity.closedHoles(b+l)np b i\/
    (ConstructorFieldInvariants.Ignored kinds l i\/b+l<=i))rho rho'.
Proof.
  intros V b np l kinds rho rho' params agree i relevant.
  destruct(Nat.lt_ge_cases i l)as[prior|outer].
  - apply(proj1(agree i));[exact prior|].
    destruct(ConstructorFieldInvariants.ordOf kinds(l-1-i))eqn:tag;[reflexivity|].
    exfalso;apply relevant;right;left;exists(l-1-i);repeat split;try lia;exact tag.
  - apply(proj2(agree i));[exact outer|].
    assert(inside:i<b+l)by(destruct(Nat.lt_ge_cases i(b+l));[assumption|exfalso;apply relevant;right;right;assumption]).
    unfold TelescopeMaskedBounds.ParamPos;split;[lia|].
    destruct(Nat.lt_ge_cases(b-1-(i-l))np);[assumption|].
    exfalso;apply relevant;left;unfold HoleMonotonicity.closedHoles;lia.
Qed.
End NestedFiniteScope.
Print Assumptions NestedFiniteScope.reading.
