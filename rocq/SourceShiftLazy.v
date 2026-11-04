(** The entire bounded lazy delta loop commutes with depth renaming. Its
    self-tail induction preserves the exact continued operands and errors. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreNative CoreReduction CoreDefEq
  SourceFrame SourceScopes SourceShift SourceShiftCalls SourceShiftQuick SourceShiftDelta SourceShiftNative
  CachedNormalFrames CachedDeltaBranches CachedLazyLoop.
Unset Implicit Arguments.
Module SourceShiftLazy.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CoreDefEq.
Definition renamed p q:=match q with Verdict v=>Verdict v|Stuck a b=>Stuck(shift p a)(shift p b)end.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma native_probe:forall (fold:bool) p d a,p<=d ->Frame d a ->
  (if fold then CoreNative.reduceNat(CoreReduction.checkerOps r)env(S d)(shift p a)else ret None)=
  mapResult(option_map(shift p))(if fold then CoreNative.reduceNat(CoreReduction.checkerOps r)env d a else ret None).
Proof. intros[];[intros;apply SourceShiftNative.native;assumption|reflexivity]. Qed.
Lemma native_frame:forall(fold:bool)d a v,
  (if fold then CoreNative.reduceNat(CoreReduction.checkerOps r)env d a else ret None)=ret(Some v) ->Frame d v.
Proof. intros[];[intros;eapply CachedNormalFrames.native;exact H|intros;discriminate]. Qed.
Theorem loop:forall budget mode p d a b,p<=d ->Frame d a ->Frame d b ->
  lazyDeltaReduction mode r env(S d)budget(shift p a)(shift p b)=
  mapResult(renamed p)(lazyDeltaReduction mode r env d budget a b).
Proof.
  induction budget as[|budget ih];intros mode p d a b hpd ha hb;[reflexivity|].
  cbn[lazyDeltaReduction];rewrite(SourceShiftQuick.offset env r shifts p d a b hpd ha hb),!SourceShift.has_fvar.
  destruct(defeqOffset r env d a b)as[err|off];[reflexivity|];cbn[bind ret];destruct off as[v|];[reflexivity|].
  eapply bind_map;[apply native_probe;[exact hpd|exact ha]|intros an han].
  destruct an as[a2|];cbn[option_map].
  - rewrite(equal_shift env r shifts p d a2 b hpd(native_frame _ d a a2 han)hb).
    destruct(CoreReduction.defeq r env d a2 b);reflexivity.
  - eapply bind_map;[apply native_probe;[exact hpd|exact hb]|intros bn hbn].
    destruct bn as[b2|];cbn[option_map].
    + rewrite(equal_shift env r shifts p d a b2 hpd ha(native_frame _ d b b2 hbn)).
      destruct(CoreReduction.defeq r env d a b2);reflexivity.
    + eapply bind_map;[apply SourceShiftDelta.step;[exact shifts|exact frames|exact scopes|exact hpd|exact ha|exact hb]|intros q hq].
      pose proof(SourceShiftDelta.step_frames env r frames scopes mode d a b q ha hb hq)as hfq.
      destruct q as[a' b'| | |];cbn[SourceShiftQuick.delta];try reflexivity.
      apply ih;[exact hpd|exact(proj1 hfq)|exact(proj2 hfq)].
Qed.
Theorem loop_frames:forall budget mode d a b q,Frame d a ->Frame d b ->
  lazyDeltaReduction mode r env d budget a b=ret q ->CachedLazyLoop.Framed d q.
Proof.
  induction budget as[|budget ih];intros mode d a b q ha hb hr;[discriminate|].
  cbn[lazyDeltaReduction]in hr;apply bind_ok in hr as[off[hoff hr]];destruct off as[v|];[inversion hr;subst;exact I|].
  apply bind_ok in hr as[an[han hr]];destruct an as[a2|].
  - apply bind_ok in hr as[v[hv hr]];inversion hr;subst;exact I.
  - apply bind_ok in hr as[bn[hbn hr]];destruct bn as[b2|].
    + apply bind_ok in hr as[v[hv hr]];inversion hr;subst;exact I.
    + apply bind_ok in hr as[ds[hds hr]].
      pose proof(SourceShiftDelta.step_frames env r frames scopes mode d a b ds ha hb hds)as hfds.
      destruct ds as[a' b'| | |];try solve[inversion hr;subst;cbn[CachedLazyLoop.Framed];auto].
      eapply ih;[exact(proj1 hfds)|exact(proj2 hfds)|exact hr].
Qed.
End Simulation.
End SourceShiftLazy.
Print Assumptions SourceShiftLazy.loop.
Print Assumptions SourceShiftLazy.loop_frames.
