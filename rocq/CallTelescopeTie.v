(** TargetCallTie: the checked restored field tower and the positivity
    tower have one length. Every domain and final major agree under the
    single actual call substitution, up to free-variable annotations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  RestoredTelescopeSyntax CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallTelescopeTie.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck RestoredTelescopeSyntax CallSubstitutionSyntax.
Lemma apps_notPi:forall xs f,NotPi f->NotPi(mkAppN f xs).
Proof. induction xs;intros f notPi;[exact notPi|apply IHxs;intros p q h;discriminate]. Qed.
Lemma hole_spine:forall ctx prog v e,nestHoleImg ctx prog v=Some e->
  exists n us args,e=mkAppN(EConst n us)args.
Proof.
  intros ctx prog;induction prog as[|h prog IH];intros v e run;cbn[nestHoleImg]in run.
  - destruct((ctxNumParams ctx<=?v)&&(v<?hiAt ctx 0));try discriminate;inversion run;repeat eexists.
  - destruct(v=?hiAt ctx(length prog));[inversion run;repeat eexists|exact(IH v e run)].
Qed.
Theorem call_notPi:forall ctx prog fvs,
  (forall x,In x fvs->exists i ty,x=EFVar i ty)->forall i,i<=length fvs->
  forall v,v<hiAt ctx(length prog)+i->NotPi(callSubst ctx prog fvs v).
Proof.
  intros ctx prog fvs vars i count v bound;unfold callSubst.
  destruct(v<?ctxNumParams ctx)eqn:parameter;[intros a b h;discriminate|].
  apply Nat.ltb_ge in parameter;destruct(v<?hiAt ctx(length prog))eqn:hole.
  - apply Nat.ltb_lt in hole;destruct(hole_present ctx prog v parameter hole)as[e image];rewrite image.
    destruct(hole_spine ctx prog v e image)as[n[us[args ->]]];apply apps_notPi;intros a b h;discriminate.
  - apply Nat.ltb_ge in hole;destruct(vars(nth(v-hiAt ctx(length prog))fvs defaultExpr)
      ltac:(apply nth_In;lia))as[n[ty ->]];intros a b h;discriminate.
Qed.
Theorem tower_length:forall xs ys X Y,NotPi X->NotPi Y->
  ErasedEq(InductiveBlocks.mkPis xs X)(InductiveBlocks.mkPis ys Y)->length xs=length ys.
Proof.
  induction xs as[|a xs IH];intros[|b ys]X Y nx ny equal;[reflexivity| | |].
  - destruct X;try discriminate;exfalso;apply(nx X1 X2);reflexivity.
  - destruct Y;try discriminate;exfalso;apply(ny Y1 Y2);reflexivity.
  - unfold ErasedEq,eraseFVarTys in equal;cbn[InductiveBlocks.mkPis replaceFVars]in equal.
    injection equal as head tail;cbn[length];f_equal;exact(IH ys X Y nx ny tail).
Qed.
Theorem tower_parts:forall xs ys X Y,length xs=length ys->
  ErasedEq(InductiveBlocks.mkPis xs X)(InductiveBlocks.mkPis ys Y)->
  Forall2 ErasedEq xs ys /\ErasedEq X Y.
Proof.
  induction xs as[|a xs IH];intros[|b ys]X Y count equal;try discriminate.
  - split;[constructor|exact equal].
  - unfold ErasedEq,eraseFVarTys in equal;cbn[InductiveBlocks.mkPis replaceFVars]in equal.
    injection equal as head tail;destruct(IH ys X Y ltac:(cbn[length]in count;lia)tail)as[fields leaf].
    split;[constructor;assumption|exact leaf].
Qed.
Lemma forall2_nth:forall A B(R:A->B->Prop)xs ys,Forall2 R xs ys->forall i x y,
  nth_error xs i=Some x->nth_error ys i=Some y->R x y.
Proof.
  intros A B R xs ys relation;induction relation;intros[|i]a b left right;try discriminate.
  - inversion left;inversion right;subst;exact H.
  - exact(IHrelation i a b left right).
Qed.
Theorem callTie:forall ctx prog fvs i D,
  (forall x,In x fvs->exists j ty,x=EFVar j ty)->i<=length fvs->
  forall nd tele teleW major leaf,fvarRange nd<=hiAt ctx(length prog)+i->
  ErasedEq(replaceFVars(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))nd)
    (InductiveBlocks.mkPis tele major)->nd=InductiveBlocks.mkPis teleW leaf->NotPi major->NotPi leaf->
  length tele=length teleW /\
  (forall l a b,nth_error tele l=Some a->nth_error teleW l=Some b->
    ErasedEq a(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)b)) /\
  ErasedEq major(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)leaf).
Proof.
  intros ctx prog fvs i D vars count nd tele teleW major leaf range checked shape noMajor noLeaf.
  pose proof(erased_trans _ _ _(erased_sym _ _ checked)(dom_substitution ctx prog fvs i D count nd range))as tied.
  rewrite shape,subst_pis in tied.
  assert(noSub:NotPi(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)leaf)).
  { apply subst_notPi;[intros v bound;exact(call_notPi ctx prog fvs vars i count v bound)|exact noLeaf]. }
  pose proof(tower_length _ _ _ _ noMajor noSub tied)as lengths;rewrite length_map in lengths.
  destruct(tower_parts tele(map(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs))teleW)
    major(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)leaf)
    ltac:(rewrite length_map;exact lengths)tied)as[domains final].
  split;[exact lengths|split;[|exact final]].
  intros l a b left right;eapply forall2_nth;[exact domains|exact left|].
  rewrite nth_error_map,right;reflexivity.
Qed.
End CallTelescopeTie.
Print Assumptions CallTelescopeTie.callTie.
