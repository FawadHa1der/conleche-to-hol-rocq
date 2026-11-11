(** Exact annotation contexts for the class comparison's canonical
    prefix variables and appended former holes. Closed former signatures
    determine the new bindings; member abstraction preserves them. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceFrame SourceConstants SourceVariableBindings SourceOpenBindings ClassAbstractionReading
  SourceFlatTableClosed ClassComparisonFrames.
Import ListNotations.
Unset Implicit Arguments.
Module ClassComparisonBindings.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck SourceFrame SourceVariableBindings.
Lemma closed_known:forall vars ty,hasFvar ty=false->Known vars ty.
Proof. intros vars ty closed i annotation member;rewrite(SourceConstants.closed_leaves ty closed)in member;contradiction. Qed.
Theorem appended_bound:forall vars tys,SourceOpenBindings.Bound vars->
  Forall(fun ty=>hasFvar ty=false /\bvarBound ty=0)tys->
  SourceOpenBindings.Bound(vars++targetHoles tys(length vars)).
Proof.
  intros vars tys bound closed i x found.
  destruct(Nat.lt_ge_cases i(length vars))as[old|new].
  - rewrite nth_error_app1 in found by exact old.
    destruct(bound i x found)as[ty[equal[framed known]]];exists ty;split;[exact equal|split;[exact framed|]].
    apply known_append;exact known.
  - rewrite nth_error_app2 in found by exact new.
    assert(index:i-length vars<length tys).
    { assert(i-length vars<length(targetHoles tys(length vars)))by(apply nth_error_Some;rewrite found;discriminate).
      unfold targetHoles in H;rewrite length_map,length_seq in H;exact H. }
    pose proof(nth_error_nth _ _ BlockRecursors.defaultExpr found)as equal.
    rewrite ClassAbstractionReading.hole_nth in equal by exact index.
    replace(length vars+(i-length vars))with i in equal by lia;subst x.
    exists(nth(i-length vars)tys BlockRecursors.defaultExpr);split;[reflexivity|].
    destruct(proj1(Forall_forall _ _)closed(nth(i-length vars)tys BlockRecursors.defaultExpr)
      ltac:(apply nth_In;exact index))as[free no_bound].
    split;[apply SourceConstants.closed_frame;assumption|apply closed_known;exact free].
Qed.
Theorem canonical_known:forall vars extra e,SourceOpenBindings.Bound vars->fvarRange e<=length vars->
  Known(vars++extra)(targetCanonParams vars e).
Proof.
  intros vars extra e bound range;apply known_images with(src:=length vars);[|exact range].
  intros i below;destruct(nth_error vars i)as[x|]eqn:found;[|apply nth_error_None in found;lia].
  exists x;split;[reflexivity|apply known_append;apply SourceOpenBindings.self;[exact bound|eapply nth_error_In;exact found]].
Qed.
Theorem abstraction_known:forall vars names levels holes,Forall(Known vars)holes->forall e,
  Known vars e->Known vars(targetAbs names levels holes e).
Proof.
  intros vars names levels holes known e;induction e;intro input;cbn[targetAbs];try exact input.
  - destruct(InductiveBlocks.levelListEq l levels);[destruct(InductiveBlocks.findNameIdx names n)as[i|]|];
      try exact input.
    destruct(Nat.lt_ge_cases i(length holes))as[bound|outside].
    + exact(proj1(Forall_forall _ _)known(nth i holes(EConst n l))ltac:(apply nth_In;exact bound)).
    + rewrite nth_overflow by exact outside;exact input.
  - apply known_app in input as[a b];apply known_app;split;auto.
  - change(Known vars(EApp e1 e2))in input;apply known_app in input as[a b].
    change(Known vars(EApp(targetAbs names levels holes e1)(targetAbs names levels holes e2)));apply known_app;split;auto.
  - change(Known vars(EApp e1 e2))in input;apply known_app in input as[a b].
    change(Known vars(EApp(targetAbs names levels holes e1)(targetAbs names levels holes e2)));apply known_app;split;auto.
  - change(Known vars(EApp e1(EApp e2 e3)))in input;apply known_app in input as[a bc];apply known_app in bc as[b c].
    change(Known vars(EApp(targetAbs names levels holes e1)(EApp(targetAbs names levels holes e2)(targetAbs names levels holes e3)))).
    apply known_app;split;[auto|apply known_app;split;auto].
  - exact(IHe input).
Qed.
Theorem compared_known:forall vars tys names levels e,SourceOpenBindings.Bound vars->
  Forall(fun ty=>hasFvar ty=false /\bvarBound ty=0)tys->fvarRange e<=length vars->
  Known(vars++targetHoles tys(length vars))
    (targetAbs names levels(targetHoles tys(length vars))(targetCanonParams vars e)).
Proof.
  intros vars tys names levels e bound closed range;apply abstraction_known.
  - apply Forall_forall;intros x member;apply SourceOpenBindings.self.
    + exact(appended_bound vars tys bound closed).
    + apply in_or_app;right;exact member.
  - exact(canonical_known vars(targetHoles tys(length vars))e bound range).
Qed.
Lemma variables_framed:forall vars,SourceOpenBindings.Bound vars->Forall(Frame(length vars))vars.
Proof.
  intros vars bound;apply Forall_forall;intros e member;apply known_frame.
  - intros i ty found;destruct(bound i(EFVar i ty)found)as[ty'[equal[frame known]]];inversion equal;subst;exact frame.
  - apply SourceOpenBindings.self;assumption.
  - apply In_nth_error in member as[i found];destruct(bound i e found)as[ty[-> _]];reflexivity.
Qed.
Theorem compared_frame:forall vars tys names levels e,SourceOpenBindings.Bound vars->
  Forall(fun ty=>hasFvar ty=false /\bvarBound ty=0)tys->fvarRange e<=length vars->bvarBound e=0->
  Frame(length vars+length tys)(targetAbs names levels(targetHoles tys(length vars))(targetCanonParams vars e)).
Proof.
  intros vars tys names levels e bound closed range no_bound.
  pose proof(appended_bound vars tys bound closed)as combined.
  assert(count:length(vars++targetHoles tys(length vars))=length vars+length tys)
    by(unfold targetHoles;rewrite length_app,length_map,length_seq;reflexivity).
  rewrite <-count;apply known_frame.
  - intros i ty found;destruct(combined i(EFVar i ty)found)as[ty'[equal[frame known]]];inversion equal;subst;exact frame.
  - exact(compared_known vars tys names levels e bound closed range).
  - assert(holes:Forall(Frame(length(vars++targetHoles tys(length vars))))(targetHoles tys(length vars))).
    { apply Forall_forall;intros h member;apply(proj1(Forall_forall _ _)(variables_framed _ combined));apply in_or_app;right;exact member. }
    pose proof(ClassComparisonFrames.abstract_bound(targetCanonParams vars e)names levels _ _ holes)as upper.
    unfold targetCanonParams in upper;rewrite SourceFlatTableClosed.replace_bound in upper.
    + unfold targetCanonParams;lia.
    + intros i x found;destruct(bound i x found)as[ty[-> _]];reflexivity.
Qed.
End ClassComparisonBindings.
Print Assumptions ClassComparisonBindings.appended_bound.
Print Assumptions ClassComparisonBindings.compared_known.
Print Assumptions ClassComparisonBindings.compared_frame.
