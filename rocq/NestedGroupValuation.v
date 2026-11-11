(** Exact valuation of the source's newly appended nested holes. Name
    reordering recovers canonical member order; old parameter expressions
    retain their readings across the appended group. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono SourceFrame SourceHoleSatisfaction NestedPosDeriv NestedHoleRelation
  NestedGroupSubstitution NestedSubstitutionReading NestedFrameFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedGroupValuation.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma combine_at:forall A B(xs:list A)(ys:list B)i x y,
  nth_error xs i=Some x->nth_error ys i=Some y->nth_error(combine xs ys)i=Some(x,y).
Proof.
  intros A B xs;induction xs as[|a xs IH];intros[|b ys][|i]x y hx hy;try discriminate.
  - inversion hx;inversion hy;reflexivity.
  - apply IH;assumption.
Qed.
Theorem hole_at:forall hi grp i p,nth_error grp i=Some p->
  nth_error(NestedPositivity.grpHoles hi grp)i=Some(EFVar(hi+i)(snd p)).
Proof.
  intros hi grp i p found;unfold NestedPositivity.grpHoles,mapIdx;rewrite nth_error_map.
  assert(index:nth_error(seq 0(length grp))i=Some i).
  { rewrite nth_error_seq;assert(test:(i<?length grp)=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite found;discriminate).
    rewrite test;reflexivity. }
  rewrite(combine_at _ _ _ _ _ _ _ index found);reflexivity.
Qed.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition groupValues(h:Name->V)(grp:list(Name*Expr)):=map(fun p=>h(fst p))grp.
Theorem hole_read:forall hi grp h rho c,In c(map fst grp)->
  interp cval env phi(HoleMonotonicity.consList(groupValues h grp)rho)
    (readAt(hi+length grp)(NestedGroupSubstitution.holeImage(map fst grp)(NestedPositivity.grpHoles hi grp)c))=h c.
Proof.
  intros hi grp h rho c member;destruct(NestedGroupSubstitution.find_exists _ _ member)as[j found].
  pose proof(InductiveBlocks.findNameIdx_sound _ _ _ found)as selected;rewrite nth_error_map in selected.
  destruct(nth_error grp j)as[[n ty]|]eqn:row;[inversion selected;subst n|discriminate].
  unfold NestedGroupSubstitution.holeImage;rewrite found.
  rewrite(nth_error_nth _ _ (ESort LZero)(hole_at hi grp j(c,ty)row));cbn[snd readAt closeN interp].
  assert(bound:j<length grp)by(apply nth_error_Some;rewrite row;discriminate).
  replace(0+(hi+length grp-1-(hi+j)))with(length(groupValues h grp)-1-j)by(unfold groupValues;rewrite length_map;lia).
  apply NestedHoleRelation.cons_low;unfold groupValues;rewrite nth_error_map,row;reflexivity.
Qed.
Theorem holes:forall names hi grp h rho,
  (forall c,In c names->In c(map fst grp))->
  NestedSubstitutionReading.readValues cval env phi(hi+length grp)(HoleMonotonicity.consList(groupValues h grp)rho)
    (NestedGroupSubstitution.reorder names(map fst grp)(NestedPositivity.grpHoles hi grp))=map h names.
Proof.
  intros names hi grp h rho members;unfold NestedSubstitutionReading.readValues,NestedGroupSubstitution.reorder.
  rewrite map_map;apply map_ext_in;intros c member;apply hole_read;apply members;exact member.
Qed.
Theorem parameters:forall hi grp h rho ds,Forall(SourceFrame.Frame hi)ds->
  NestedSubstitutionReading.readValues cval env phi(hi+length grp)(HoleMonotonicity.consList(groupValues h grp)rho)ds=
    NestedSubstitutionReading.readValues cval env phi hi rho ds.
Proof.
  intros hi grp h rho ds frames;unfold NestedSubstitutionReading.readValues;apply map_ext_in;intros e member.
  replace(length grp)with(length(groupValues h grp))by(unfold groupValues;rewrite length_map;reflexivity).
  apply SourceHoleSatisfaction.lift_read;exact(proj1(Forall_forall _ _)frames e member).
Qed.
Lemma append:forall(xs ys:list V)rho,HoleMonotonicity.consList(xs++ys)rho=
  HoleMonotonicity.consList ys(HoleMonotonicity.consList xs rho).
Proof. induction xs;intros;[reflexivity|cbn[List.app HoleMonotonicity.consList];apply IHxs]. Qed.
Theorem source_frame:forall names hi grp h rho ds base,
  (forall c,In c names->In c(map fst grp))->Forall(SourceFrame.Frame hi)ds->
  NestedFrameFields.sourceFrame cval env phi ds
    (NestedGroupSubstitution.reorder names(map fst grp)(NestedPositivity.grpHoles hi grp))
    (hi+length grp)(HoleMonotonicity.consList(groupValues h grp)rho)base=
  HoleMonotonicity.consList(map h names)
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi rho ds)base).
Proof.
  intros names hi grp h rho ds base members frames;unfold NestedFrameFields.sourceFrame,NestedSubstitutionReading.readValues at 1.
  rewrite map_app,append;fold(NestedSubstitutionReading.readValues cval env phi(hi+length grp)
    (HoleMonotonicity.consList(groupValues h grp)rho)ds).
  rewrite parameters by exact frames.
  rewrite <-(holes names hi grp h rho members);reflexivity.
Qed.
End Values.
End NestedGroupValuation.
Print Assumptions NestedGroupValuation.source_frame.
