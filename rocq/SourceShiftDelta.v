(** Lazy delta unfolding, projection priority and reversed-spine comparison
    commute with annotated fvar renaming. Continued pairs retain frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockInstall IotaExecution CoreLiterals CoreReduction CoreDefEq
  SourceFrame SourceScopes SourceShift SourceShiftCalls SourceShiftReduction SourceShiftLists SourceShiftQuick
  CachedNormalFrames CachedDeltaBranches.
Unset Implicit Arguments.
Module SourceShiftDelta.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftCalls CoreDefEq.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma heads:forall p a b,CoreReduction.sameConstHeads(shift p a)(shift p b)=CoreReduction.sameConstHeads a b.
Proof.
  intros p a b;destruct a;destruct b;cbn[shift CoreReduction.sameConstHeads];try reflexivity;
    try solve[repeat match goal with |-context[if ?c then _ else _]=>destruct c end;reflexivity].
  rewrite !SourceShift.head;destruct(getAppFn a1);destruct(getAppFn b1);cbn[shift];try reflexivity;
    repeat match goal with |-context[if ?c then _ else _]=>destruct c end;reflexivity.
Qed.
Theorem spine:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  defeqSpine r env(S d)(shift p a)(shift p b)=defeqSpine r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold defeqSpine;rewrite !SourceShift.head,!SourceShift.args,!length_map.
  destruct(getAppFn a);destruct(getAppFn b);cbn[shift];try reflexivity;
    try solve[repeat match goal with |-context[if ?c then _ else _]=>destruct c end;reflexivity].
  destruct(Name_eqb n n0 && (length(getAppArgs a)=?length(getAppArgs b)));[|reflexivity].
  destruct(UniverseCompare.isEquivList l l0)as[[]|];try reflexivity.
  rewrite <-!map_rev;apply SourceShiftLists.comparison;[exact shifts|exact hpd|apply Forall_rev;apply SourceShiftLists.args_frame;exact ha|apply Forall_rev;apply SourceShiftLists.args_frame;exact hb].
Qed.
Theorem left:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  deltaLeft mode r env(S d)(shift p a)(shift p b)=mapResult(SourceShiftQuick.delta p)(deltaLeft mode r env d a b).
Proof.
  intros mode p d a b hpd ha hb;unfold deltaLeft;rewrite(SourceShiftReduction.delta env scopes).
  destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hu;[|reflexivity];cbn[option_map].
  pose proof(CachedNormalFrames.delta env scopes d a a2 ha hu)as h2.
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact h2]|intros w hw].
  apply SourceShiftQuick.delta_quick;[exact shifts|exact frames|exact hpd|eapply core_frames;[exact frames|exact h2|exact hw]|exact hb].
Qed.
Theorem right:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  deltaRight mode r env(S d)(shift p a)(shift p b)=mapResult(SourceShiftQuick.delta p)(deltaRight mode r env d a b).
Proof.
  intros mode p d a b hpd ha hb;unfold deltaRight;rewrite(SourceShiftReduction.delta env scopes).
  destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hu;[|reflexivity];cbn[option_map].
  pose proof(CachedNormalFrames.delta env scopes d b b2 hb hu)as h2.
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact h2]|intros w hw].
  apply SourceShiftQuick.delta_quick;[exact shifts|exact frames|exact hpd|exact ha|eapply core_frames;[exact frames|exact h2|exact hw]].
Qed.
Theorem both:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  deltaBoth mode r env(S d)(shift p a)(shift p b)=mapResult(SourceShiftQuick.delta p)(deltaBoth mode r env d a b).
Proof.
  intros mode p d a b hpd ha hb;unfold deltaBoth;rewrite !(SourceShiftReduction.delta env scopes).
  destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hua;[|reflexivity];destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hub;[|reflexivity];cbn[option_map].
  pose proof(CachedNormalFrames.delta env scopes d a a2 ha hua)as ha2.
  pose proof(CachedNormalFrames.delta env scopes d b b2 hb hub)as hb2.
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact ha2]|intros x hx].
  eapply bind_map;[apply core_shift;[exact shifts|exact hpd|exact hb2]|intros y hy].
  apply SourceShiftQuick.delta_quick;[exact shifts|exact frames|exact hpd|eapply core_frames;[exact frames|exact ha2|exact hx]|eapply core_frames;[exact frames|exact hb2|exact hy]].
Qed.
Lemma projection_frame:forall d e v,Frame d e ->tryUnfoldProjApp r env d e=ret(Some v) ->Frame d v.
Proof.
  intros d e v he hr;unfold tryUnfoldProjApp in hr;destruct(headIsProj e);[|discriminate].
  apply bind_ok in hr as[w[hw hr]];destruct(eqExpr w e);[discriminate|inversion hr;subst;eapply core_frames;[exact frames|exact he|exact hw]].
Qed.
Theorem step:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  lazyDeltaStep mode r env(S d)(shift p a)(shift p b)=mapResult(SourceShiftQuick.delta p)(lazyDeltaStep mode r env d a b).
Proof.
  intros mode p d a b hpd ha hb;unfold lazyDeltaStep;rewrite !SourceShiftReduction.unfoldable,!SourceShiftReduction.hint,heads.
  destruct(CoreReduction.unfoldableHead env a);destruct(CoreReduction.unfoldableHead env b).
  - destruct(hintLt(CoreReduction.headHint env b)(CoreReduction.headHint env a));[apply left;assumption|].
    destruct(hintLt(CoreReduction.headHint env a)(CoreReduction.headHint env b));[apply right;assumption|].
    destruct(sameRegular(CoreReduction.headHint env a)(CoreReduction.headHint env b)&&CoreReduction.sameConstHeads a b).
    + rewrite(spine p d a b hpd ha hb);destruct(defeqSpine r env d a b)as[err|ok];[reflexivity|].
      cbn[bind ret];destruct ok;[reflexivity|apply both;assumption].
    + cbn[bind ret];apply both;assumption.
  - eapply bind_map;[apply SourceShiftQuick.projection;[exact shifts|exact hpd|exact hb]|intros ob hob].
    destruct ob as[b2|];cbn[option_map];[apply SourceShiftQuick.delta_quick;[exact shifts|exact frames|exact hpd|exact ha|eapply projection_frame;[exact hb|exact hob]]|apply left;assumption].
  - eapply bind_map;[apply SourceShiftQuick.projection;[exact shifts|exact hpd|exact ha]|intros oa hoa].
    destruct oa as[a2|];cbn[option_map];[apply SourceShiftQuick.delta_quick;[exact shifts|exact frames|exact hpd|eapply projection_frame;[exact ha|exact hoa]|exact hb]|apply right;assumption].
  - reflexivity.
Qed.
Lemma quick_frames:forall mode d a b q,Frame d a ->Frame d b ->deltaQuick mode r env d a b=ret q ->CachedDeltaBranches.Framed d q.
Proof.
  intros mode d a b q ha hb hr;unfold deltaQuick in hr;apply bind_ok in hr as[off[ho hr]].
  destruct off as[[]|];inversion hr;subst;cbn[CachedDeltaBranches.Framed];auto.
Qed.
Lemma left_frames:forall mode d a b q,Frame d a ->Frame d b ->deltaLeft mode r env d a b=ret q ->CachedDeltaBranches.Framed d q.
Proof.
  intros mode d a b q ha hb hr;unfold deltaLeft in hr;destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hu;
    [|inversion hr;subst;exact I].
  apply bind_ok in hr as[w[hw hr]];eapply quick_frames;[|exact hb|exact hr].
  eapply core_frames;[exact frames|exact(CachedNormalFrames.delta env scopes d a a2 ha hu)|exact hw].
Qed.
Lemma right_frames:forall mode d a b q,Frame d a ->Frame d b ->deltaRight mode r env d a b=ret q ->CachedDeltaBranches.Framed d q.
Proof.
  intros mode d a b q ha hb hr;unfold deltaRight in hr;destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hu;
    [|inversion hr;subst;exact I].
  apply bind_ok in hr as[w[hw hr]];eapply quick_frames;[exact ha| |exact hr].
  eapply core_frames;[exact frames|exact(CachedNormalFrames.delta env scopes d b b2 hb hu)|exact hw].
Qed.
Lemma both_frames:forall mode d a b q,Frame d a ->Frame d b ->deltaBoth mode r env d a b=ret q ->CachedDeltaBranches.Framed d q.
Proof.
  intros mode d a b q ha hb hr;unfold deltaBoth in hr;
    destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hua;[|inversion hr;subst;exact I];
    destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hub;[|inversion hr;subst;exact I].
  apply bind_ok in hr as[x[hx hr]];apply bind_ok in hr as[y[hy hr]].
  eapply quick_frames;[eapply core_frames;[exact frames|exact(CachedNormalFrames.delta env scopes d a a2 ha hua)|exact hx]|
    eapply core_frames;[exact frames|exact(CachedNormalFrames.delta env scopes d b b2 hb hub)|exact hy]|exact hr].
Qed.
Theorem step_frames:forall mode d a b q,Frame d a ->Frame d b ->lazyDeltaStep mode r env d a b=ret q ->CachedDeltaBranches.Framed d q.
Proof.
  intros mode d a b q ha hb hr;unfold lazyDeltaStep in hr;
    destruct(CoreReduction.unfoldableHead env a);destruct(CoreReduction.unfoldableHead env b).
  - destruct(hintLt(CoreReduction.headHint env b)(CoreReduction.headHint env a));[eapply left_frames;[exact ha|exact hb|exact hr]|].
    destruct(hintLt(CoreReduction.headHint env a)(CoreReduction.headHint env b));[eapply right_frames;[exact ha|exact hb|exact hr]|].
    apply bind_ok in hr as[same[hs hr]];destruct same;[inversion hr;subst;exact I|eapply both_frames;[exact ha|exact hb|exact hr]].
  - apply bind_ok in hr as[ob[hob hr]];destruct ob as[b2|];
      [eapply quick_frames;[exact ha|eapply projection_frame;[exact hb|exact hob]|exact hr]|eapply left_frames;[exact ha|exact hb|exact hr]].
  - apply bind_ok in hr as[oa[hoa hr]];destruct oa as[a2|];
      [eapply quick_frames;[eapply projection_frame;[exact ha|exact hoa]|exact hb|exact hr]|eapply right_frames;[exact ha|exact hb|exact hr]].
  - inversion hr;subst;exact I.
Qed.
End Simulation.
End SourceShiftDelta.
Print Assumptions SourceShiftDelta.step.
Print Assumptions SourceShiftDelta.step_frames.
