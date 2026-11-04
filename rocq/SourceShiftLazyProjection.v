(** Projection-pair equality retains the source's exact lazy-delta priority
    and fallback operands at every internal loop budget. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreDefEq SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceShiftQuick SourceShiftDelta SourceShiftProjection.
Unset Implicit Arguments.
Module SourceShiftLazyProjection.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CoreDefEq.
Local Opaque CoreDefEq.defeqLoopFuel.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma fallback:forall mode p d sn i a b,p<=d ->Frame d a ->Frame d b ->
  (x<-CoreReduction.reduceProjCore mode r env(S d)sn i(shift p a);;
    match x with Some x=>y<-CoreReduction.reduceProjCore mode r env(S d)sn i(shift p b);;
      match y with Some y=>CoreReduction.defeq r env(S d)x y|None=>CoreReduction.defeq r env(S d)(shift p a)(shift p b)end
    |None=>CoreReduction.defeq r env(S d)(shift p a)(shift p b)end)=
  (x<-CoreReduction.reduceProjCore mode r env d sn i a;;
    match x with Some x=>y<-CoreReduction.reduceProjCore mode r env d sn i b;;
      match y with Some y=>CoreReduction.defeq r env d x y|None=>CoreReduction.defeq r env d a b end
    |None=>CoreReduction.defeq r env d a b end).
Proof.
  intros mode p d sn i a b hpd ha hb.
  eapply bind_same;[apply SourceShiftProjection.projection;[exact shifts|exact hpd|exact ha]|intros oa hoa].
  destruct oa as[x|];cbn[option_map];[|apply equal_shift;assumption].
  eapply bind_same;[apply SourceShiftProjection.projection;[exact shifts|exact hpd|exact hb]|intros ob hob].
  destruct ob as[y|];cbn[option_map];[|apply equal_shift;assumption].
  apply equal_shift;[exact shifts|exact hpd|eapply SourceShiftProjection.projection_frame;[exact frames|exact ha|exact hoa]|
    eapply SourceShiftProjection.projection_frame;[exact frames|exact hb|exact hob]].
Qed.
Theorem loop:forall budget mode p d sn i a b,p<=d ->Frame d a ->Frame d b ->
  lazyDeltaProjReduction mode r env(S d)sn i budget(shift p a)(shift p b)=
  lazyDeltaProjReduction mode r env d sn i budget a b.
Proof.
  induction budget as[|budget ih];intros mode p d sn i a b hpd ha hb;[reflexivity|].
  cbn[lazyDeltaProjReduction];eapply bind_same;
    [apply SourceShiftDelta.step;[exact shifts|exact frames|exact scopes|exact hpd|exact ha|exact hb]|intros q hq].
  pose proof(SourceShiftDelta.step_frames env r frames scopes mode d a b q ha hb hq)as hfq.
  destruct q as[a' b'| | |];cbn[SourceShiftQuick.delta];[apply ih;[exact hpd|exact(proj1 hfq)|exact(proj2 hfq)]|reflexivity|apply fallback;assumption|apply fallback;assumption].
Qed.
Theorem pair:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  defeqProjPair mode r env(S d)(shift p a)(shift p b)=defeqProjPair mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;destruct a;destruct b;cbn[shift defeqProjPair];try reflexivity;
    try solve[repeat match goal with|-context[if ?c then _ else _]=>destruct c end;reflexivity].
  destruct(Name_eqb n n1&&(n0=?n2));[apply loop;assumption|reflexivity].
Qed.
End Simulation.
End SourceShiftLazyProjection.
Print Assumptions SourceShiftLazyProjection.loop.
Print Assumptions SourceShiftLazyProjection.pair.
