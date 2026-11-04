(** Exact self-tail outer weak-head normalization under source depth
    renaming. Native reduction retains priority over delta unfolding. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreNative CoreReduction SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftNative CachedNormalFrames.
Unset Implicit Arguments.
Module SourceShiftNormal.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Local Opaque CoreReduction.whnfLoopFuel.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Theorem loop:forall budget p d e,p<=d ->Frame d e ->
  CoreReduction.whnfLoop r env(S d)budget(shift p e)=mapResult(shift p)(CoreReduction.whnfLoop r env d budget e).
Proof.
  induction budget as[|budget ih];intros p d e hpd he;[reflexivity|];cbn[CoreReduction.whnfLoop CoreReduction.whnfStep].
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact he]|intros e1 h1].
  pose proof(core_frames env r frames false d e e1 he h1)as hf1.
  eapply bind_map;[apply SourceShiftNative.native;[exact shifts|exact hpd|exact hf1]|intros step hs].
  destruct step as[e2|];cbn[option_map].
  - apply ih;[exact hpd|eapply CachedNormalFrames.native;exact hs].
  - rewrite(SourceShiftReduction.delta env scopes);destruct(CoreReduction.unfoldDefinition env e1)as[e2|]eqn:hu;[|reflexivity].
    cbn[option_map];apply ih;[exact hpd|exact(CachedNormalFrames.delta env scopes d e1 e2 hf1 hu)].
Qed.
Theorem loop_frames:forall budget d e v,Frame d e ->CoreReduction.whnfLoop r env d budget e=ret v ->Frame d v.
Proof.
  induction budget as[|budget ih];intros d e v he hr;[discriminate|];cbn[CoreReduction.whnfLoop CoreReduction.whnfStep]in hr.
  apply bind_ok in hr as[e1[h1 hr]];pose proof(core_frames env r frames false d e e1 he h1)as hf1.
  apply bind_ok in hr as[step[hs hr]];destruct step as[e2|].
  - eapply ih;[eapply CachedNormalFrames.native;exact hs|exact hr].
  - destruct(CoreReduction.unfoldDefinition env e1)as[e2|]eqn:hu;[eapply ih;[exact(CachedNormalFrames.delta env scopes d e1 e2 hf1 hu)|exact hr]|inversion hr;subst;exact hf1].
Qed.
Theorem body:forall p d e,p<=d ->Frame d e ->
  CoreReduction.whnfBody r env(S d)(shift p e)=mapResult(shift p)(CoreReduction.whnfBody r env d e).
Proof. intros;apply loop;assumption. Qed.
Theorem body_frames:forall d e v,Frame d e ->CoreReduction.whnfBody r env d e=ret v ->Frame d v.
Proof. intros;eapply loop_frames;[exact H|exact H0]. Qed.
End Simulation.
End SourceShiftNormal.
Print Assumptions SourceShiftNormal.body.
Print Assumptions SourceShiftNormal.body_frames.
