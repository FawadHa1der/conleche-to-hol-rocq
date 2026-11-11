(** The actual member-hole frame for an arbitrary nested root telescope.
    Candidate tuples vary independently; parameters remain fixed, and the
    relation is symmetric and left-reflexive as in upstream HoleRelA. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity HoleMono HoleAcc HoleFrame FlatPosAcc FlatPosMono
  NestedComparableRelation TelescopeMaskedBounds.
Import ListNotations.
Unset Implicit Arguments.
Module NestedMemberFrame.
Import BlockPositivity.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation q:=(MemberHoleFrames.MemberQ k ids).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->
  nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem hole_frame:FlatPositivityAcc.AccHoleFrame ctx[](hiAt ctx 0)q rel.
Proof.
  split.
  - intros rho rho' related i outside.
    pose proof(MemberHoleFrames.accRel_tagr C M H cval env phi w k u ids params rho rho' related(fun _=>true)i)as equal.
    apply(proj2 equal);cbn;destruct(Nat.le_gt_cases k i);[assumption|].
    exfalso;apply outside;unfold HoleMonotonicity.closedHoles,hiAt;cbn[length];rewrite!Nat.add_0_r;lia.
  - intros i h selected;unfold nestHoleAt in selected.
    destruct(ctxNumParams ctx<=?i)eqn:lower;[apply Nat.leb_le in lower|discriminate].
    cbn[length]in selected;rewrite app_nil_r in selected;unfold rootHoles in selected;rewrite nth_error_map in selected.
    destruct(nth_error(ctxNames ctx)(i-ctxNumParams ctx))as[name|]eqn:found;[|discriminate].
    inversion selected;subst h;exists(i-ctxNumParams ctx);split.
    + apply nth_error_Some;rewrite found;discriminate.
    + split;[unfold hiAt;cbn[length];lia|cbn;apply arity;exact found].
Qed.
Theorem symmetric:NestedComparableRelation.Symmetric rel.
Proof. intros rho rho' related;exact(MemberHoleFrames.accRel_sym C M H cval env phi w k u ids params rho rho' related). Qed.
Theorem left:NestedComparableRelation.LeftReflexive rel.
Proof. intros rho rho'[X[Y[typed[typed'[-> ->]]]]];exact(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params X typed). Qed.
Theorem parameter_agreement:forall X Y i,TelescopeMaskedBounds.ParamPos(hiAt ctx 0)(ctxNumParams ctx)i->frame X i=frame Y i.
Proof.
  intros X Y i[inside parameter];unfold hiAt in inside,parameter;cbn[length]in inside,parameter.
  rewrite!MemberHoleFrames.frame_param by lia;reflexivity.
Qed.
End Frame.
End NestedMemberFrame.
Print Assumptions NestedMemberFrame.hole_frame.
