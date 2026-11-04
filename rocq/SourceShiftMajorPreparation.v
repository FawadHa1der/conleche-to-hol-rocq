(** Complete major preparation under depth renaming: raw K rescue, raw
    structure/And rescue, and the exact normalization/literal fallback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreReduction SourceFrame
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftMajorConversion CachedLiteralReduction CachedMajorPreparation.
Unset Implicit Arguments.
Module SourceShiftMajorPreparation.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls.
Lemma is_string:forall e p,isStrLit(shift p e)=isStrLit e.
Proof. intros;destruct e;cbn[shift isStrLit];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma literal:forall p d e,p<=d ->Frame d e ->
  litMajorToCtor(CoreReduction.checkerOps r)env(S d)(shift p e)=mapResult(shift p)(litMajorToCtor(CoreReduction.checkerOps r)env d e).
Proof.
  intros p d e hpd he;destruct e;cbn[shift litMajorToCtor litToCtorIfNat mapResult ret];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct l;cbn[litMajorToCtor litToCtorIfNat].
    + destruct(natLitSupported env);[cbn[mapResult ret];rewrite SourceShiftReduction.nat_constructor;reflexivity|reflexivity].
    + destruct(strLitSupported env);[|reflexivity].
      cbn[CoreReduction.checkerOps opWhnf];pose proof(normal_shift env r shifts p d(strLitToConstructor l)hpd(CachedLiteralReduction.str_frame d l))as h.
      rewrite SourceShiftReduction.string_constructor in h;exact h.
Qed.
Lemma literal_frame:forall d e v,Frame d e ->litMajorToCtor(CoreReduction.checkerOps r)env d e=ret v ->Frame d v.
Proof.
  intros d e v he hr;destruct e;cbn[litMajorToCtor litToCtorIfNat]in hr;try solve[inversion hr;subst;exact he].
  destruct l;cbn[litMajorToCtor litToCtorIfNat]in hr.
  - destruct(natLitSupported env);inversion hr;subst;[apply CachedLiteralReduction.nat_frame|exact he].
  - destruct(strLitSupported env);[eapply normal_frames;[exact frames|apply CachedLiteralReduction.str_frame|exact hr]|inversion hr;subst;exact he].
Qed.
Lemma raw:forall mode p d c rules major,p<=d ->Frame d major ->
  (if isStrLit(shift p major)then ret(shift p major)else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env(S d)c rules(shift p major))=
  mapResult(shift p)(if isStrLit major then ret major else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d c rules major).
Proof.
  intros;rewrite is_string;destruct(isStrLit major);[reflexivity|apply SourceShiftMajorConversion.conversion;assumption].
Qed.
Lemma raw_frame:forall mode d c rules major v,Frame d major ->
  (if isStrLit major then ret major else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d c rules major)=ret v ->Frame d v.
Proof.
  intros mode d c rules major v hm hr;destruct(isStrLit major);[inversion hr;subst;exact hm|eapply SourceShiftMajorConversion.conversion_frame;[exact hm|exact hr]].
Qed.
Lemma fallback:forall mode p d c rules major,p<=d ->Frame d major ->
  CachedMajorPreparation.fallback mode r env(S d)c rules(shift p major)=mapResult(shift p)(CachedMajorPreparation.fallback mode r env d c rules major).
Proof.
  intros mode p d c rules major hpd hm;unfold CachedMajorPreparation.fallback.
  eapply bind_map;[apply normal_shift;[exact shifts|exact hpd|exact hm]|intros m0 h0].
  pose proof(normal_frames env r frames d major m0 hm h0)as hf0.
  eapply bind_map;[apply literal;[exact hpd|exact hf0]|intros m1 h1].
  apply SourceShiftMajorConversion.conversion;[exact shifts|exact frames|exact hpd|eapply literal_frame;[exact hf0|exact h1]].
Qed.
Lemma fallback_frame:forall mode d c rules major v,Frame d major ->CachedMajorPreparation.fallback mode r env d c rules major=ret v ->Frame d v.
Proof.
  intros mode d c rules major v hm hr;unfold CachedMajorPreparation.fallback in hr;apply bind_ok in hr as[m0[h0 hr]];apply bind_ok in hr as[m1[h1 hr]].
  eapply SourceShiftMajorConversion.conversion_frame;[eapply literal_frame;[eapply normal_frames;[exact frames|exact hm|exact h0]|exact h1]|exact hr].
Qed.
Theorem prepare:forall mode p d c rules major,p<=d ->Frame d major ->
  MajorPreparation.prepareMajor mode(CoreReduction.majorCalls r)env(S d)c rules(shift p major)=
  mapResult(shift p)(MajorPreparation.prepareMajor mode(CoreReduction.majorCalls r)env d c rules major).
Proof.
  intros mode p d c rules major hpd hm;unfold MajorPreparation.prepareMajor;destruct(IotaExecution.recRuleK rules).
  - eapply bind_map;[apply SourceShiftMajorConversion.conversion;[exact shifts|exact frames|exact hpd|exact hm]|intros mk hk].
    rewrite SourceShiftReduction.constructor;destruct(MajorPreparation.isCtorApp env mk);[|reflexivity].
    apply literal;[exact hpd|eapply SourceShiftMajorConversion.conversion_frame;[exact hm|exact hk]].
  - eapply bind_map;[apply raw;[exact hpd|exact hm]|intros me he].
    rewrite SourceShiftReduction.constructor;destruct(MajorPreparation.isCtorApp env me);[reflexivity|].
    apply fallback;[exact hpd|eapply raw_frame;[exact hm|exact he]].
Qed.
Theorem prepare_frame:forall mode d c rules major v,Frame d major ->
  MajorPreparation.prepareMajor mode(CoreReduction.majorCalls r)env d c rules major=ret v ->Frame d v.
Proof.
  intros mode d c rules major v hm hr;unfold MajorPreparation.prepareMajor in hr;destruct(IotaExecution.recRuleK rules).
  - apply bind_ok in hr as[mk[hk hr]].
    pose proof(SourceShiftMajorConversion.conversion_frame env r mode d c rules major mk hm hk)as hmk.
    destruct(MajorPreparation.isCtorApp env mk);[eapply literal_frame;[exact hmk|exact hr]|inversion hr;subst;exact hmk].
  - apply bind_ok in hr as[me[he hr]];pose proof(raw_frame mode d c rules major me hm he)as hme.
    destruct(MajorPreparation.isCtorApp env me);[inversion hr;subst;exact hme|eapply fallback_frame;[exact hme|exact hr]].
Qed.
End Simulation.
End SourceShiftMajorPreparation.
Print Assumptions SourceShiftMajorPreparation.prepare.
Print Assumptions SourceShiftMajorPreparation.prepare_frame.
