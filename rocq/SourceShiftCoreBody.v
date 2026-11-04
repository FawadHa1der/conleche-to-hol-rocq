(** The complete pure core weak-head body commutes with source depth
    renaming. Its frames follow structurally from the installed scope invariants. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall MajorPreparation CoreReduction SourceFrame SourceReduction SourceScopes
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftIota SourceShiftProjection CachedStoredFrames CachedIotaFrames.
Unset Implicit Arguments.
Module SourceShiftCoreBody.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Definition appTail mode cheap d w a:=match w with
  |ELam _ body=>CoreReduction.whnfCore r cheap env d(instantiate1 body a 0)
  |_=>step<-MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a);;
    match step with Some e=>CoreReduction.whnfCore r cheap env d e|None=>ret(EApp w a)end end.
Lemma tail:forall mode cheap p d w a,p<=d ->Frame d w ->Frame d a ->
  appTail mode cheap(S d)(shift p w)(shift p a)=mapResult(shift p)(appTail mode cheap d w a).
Proof.
  intros mode cheap p d w a hpd hw ha.
  assert(happ:Frame d(EApp w a))by(apply SourceReduction.frame_app;auto).
  pose proof(SourceShiftIota.run env r shifts frames scopes rules_scope rhs_scope mode p d(EApp w a)hpd happ)as hiota.
  assert(hifr:forall v,MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a)=ret(Some v) ->Frame d v).
  { intros;eapply SourceShiftIota.run_frame;[exact frames|exact rhs_scope|exact happ|exact H]. }
  destruct w;cbn[appTail shift]in *;
    try solve[eapply bind_map;[exact hiota|intros step hs;destruct step as[v|];cbn[option_map];[apply core_shift;[exact shifts|exact hpd|exact(hifr v hs)]|reflexivity]]].
  - destruct(p<=?n)eqn:hp;cbn[appTail]in *;eapply bind_map;try exact hiota;
      intros step hs;destruct step as[v|];cbn[option_map];
      try solve[apply core_shift;[exact shifts|exact hpd|exact(hifr v hs)]];
      cbn[mapResult ret shift];rewrite hp;reflexivity.
  - apply SourceReduction.frame_lam in hw as[hA[hbody[hbound hleaves]]].
    rewrite <-SourceShift.instantiate;apply core_shift;[exact shifts|exact hpd|apply frame_instantiate;assumption].
Qed.
Lemma tail_frame:forall mode cheap d w a v,Frame d w ->Frame d a ->appTail mode cheap d w a=ret v ->Frame d v.
Proof.
  intros mode cheap d w a v hw ha hr.
  assert(happ:Frame d(EApp w a))by(apply SourceReduction.frame_app;auto).
  assert(hifr:forall v,MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a)=ret(Some v) ->Frame d v).
  { intros;eapply SourceShiftIota.run_frame;[exact frames|exact rhs_scope|exact happ|exact H]. }
  destruct w;cbn[appTail]in hr;
    try solve[apply bind_ok in hr as[step[hs hr]];destruct step as[e|];[eapply core_frames;[exact frames|exact(hifr e hs)|exact hr]|inversion hr;subst;exact happ]].
  apply SourceReduction.frame_lam in hw as[hA[hbody[hbound hleaves]]].
  eapply core_frames;[exact frames| |exact hr];apply frame_instantiate;assumption.
Qed.
Theorem body:forall mode cheap p d e,p<=d ->Frame d e ->
  CoreReduction.whnfCoreBody mode r env cheap(S d)(shift p e)=mapResult(shift p)(CoreReduction.whnfCoreBody mode r env cheap d e).
Proof.
  intros mode cheap p d e hpd he;destruct e;cbn[shift CoreReduction.whnfCoreBody mapResult ret];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - apply SourceReduction.frame_app in he as[hf ha].
    eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact hf]|intros w hw].
    apply tail;[exact hpd|eapply core_frames;[exact frames|exact hf|exact hw]|exact ha].
  - apply SourceReduction.frame_let in he as[ht[hv[hb[hbound hleaves]]]].
    rewrite <-SourceShift.instantiate;apply core_shift;[exact shifts|exact hpd|apply frame_instantiate;assumption].
  - change(Frame d e)in he;eapply bind_map.
    + destruct cheap;[apply core_shift|apply normal_shift];assumption.
    + intros c hc.
      assert(hfc:Frame d c)by(destruct cheap;[eapply core_frames|eapply normal_frames];[exact frames|exact he|exact hc|exact frames|exact he|exact hc]).
      eapply bind_map;[apply SourceShiftProjection.projection;[exact shifts|exact hpd|exact hfc]|intros step hs].
      destruct step as[v|];cbn[option_map];[apply core_shift;[exact shifts|exact hpd|eapply SourceShiftProjection.projection_frame;[exact frames|exact hfc|exact hs]]|reflexivity].
Qed.
Theorem body_frame:forall mode cheap d e v,Frame d e ->CoreReduction.whnfCoreBody mode r env cheap d e=ret v ->Frame d v.
Proof.
  intros mode cheap d e v he hr;destruct e;cbn[CoreReduction.whnfCoreBody]in hr;try discriminate;try solve[inversion hr;subst;exact he].
  - apply SourceReduction.frame_app in he as[hf ha];apply bind_ok in hr as[w[hw hr]].
    eapply tail_frame;[eapply core_frames;[exact frames|exact hf|exact hw]|exact ha|exact hr].
  - apply SourceReduction.frame_let in he as[ht[hv[hb[hbound hleaves]]]].
    eapply core_frames;[exact frames| |exact hr];apply frame_instantiate;assumption.
  - change(Frame d e)in he;apply bind_ok in hr as[c[hc hr]].
    assert(hfc:Frame d c)by(destruct cheap;[eapply core_frames|eapply normal_frames];[exact frames|exact he|exact hc|exact frames|exact he|exact hc]).
    apply bind_ok in hr as[step[hs hr]];destruct step as[e'|];[|inversion hr;subst;exact he].
    eapply core_frames;[exact frames|eapply SourceShiftProjection.projection_frame;[exact frames|exact hfc|exact hs]|exact hr].
Qed.
End Simulation.
End SourceShiftCoreBody.
Print Assumptions SourceShiftCoreBody.body.
Print Assumptions SourceShiftCoreBody.body_frame.
