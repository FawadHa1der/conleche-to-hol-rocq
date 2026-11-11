(** Structural erasure equations for the exact class and rule telescope
    operations. They retain successful runs, avoiding default list values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CanonicalHoleSyntax CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallErasedSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma head:forall e,getAppFn(eraseFVarTys e)=eraseFVarTys(getAppFn e).
Proof. induction e;unfold eraseFVarTys in *;cbn[replaceFVars getAppFn];congruence. Qed.
Lemma args:forall e,getAppArgs(eraseFVarTys e)=map eraseFVarTys(getAppArgs e).
Proof.
  induction e;unfold eraseFVarTys in *;cbn[replaceFVars getAppArgs map];try reflexivity;rewrite IHe1,map_app;reflexivity.
Qed.
Lemma apps:forall xs f,eraseFVarTys(mkAppN f xs)=mkAppN(eraseFVarTys f)(map eraseFVarTys xs).
Proof. induction xs;intro f;[reflexivity|unfold eraseFVarTys in *;cbn[mkAppN map];apply IHxs]. Qed.
Theorem named:forall a b,ErasedEq a b->forall n us,getAppFn a=EConst n us->getAppFn b=EConst n us.
Proof.
  intros a b equal n us named;unfold ErasedEq in equal;pose proof(f_equal getAppFn equal)as same.
  rewrite !head,named in same;destruct(getAppFn b);try discriminate;inversion same;reflexivity.
Qed.
Lemma arguments:forall a b,ErasedEq a b->map eraseFVarTys(getAppArgs a)=map eraseFVarTys(getAppArgs b).
Proof. intros a b equal;unfold ErasedEq in equal;rewrite <-!args,equal;reflexivity. Qed.
Lemma strips:forall n e,
  option_map(fun q=>(map eraseFVarTys(fst q),eraseFVarTys(snd q)))(InductiveBlocks.stripPis n e)=
    InductiveBlocks.stripPis n(eraseFVarTys e).
Proof.
  induction n;intro e;[reflexivity|destruct e;try reflexivity].
  change(option_map(fun q=>(map eraseFVarTys(fst q),eraseFVarTys(snd q)))
    (option_map(fun q=>(e1::fst q,snd q))(InductiveBlocks.stripPis n e2))=
    option_map(fun q=>(eraseFVarTys e1::fst q,snd q))(InductiveBlocks.stripPis n(eraseFVarTys e2))).
  rewrite <-(IHn e2);destruct(InductiveBlocks.stripPis n e2)as[[ds leaf]|];reflexivity.
Qed.
Theorem strip_related:forall n a b,ErasedEq a b->forall ds leaf,
  InductiveBlocks.stripPis n a=Some(ds,leaf)->exists ds' leaf',
    InductiveBlocks.stripPis n b=Some(ds',leaf') /\map eraseFVarTys ds=map eraseFVarTys ds' /\ErasedEq leaf leaf'.
Proof.
  intros n a b equal ds leaf run;pose proof(strips n a)as same;rewrite run in same;cbn[option_map fst snd]in same.
  unfold ErasedEq in equal;rewrite equal,<-(strips n b)in same.
  destruct(InductiveBlocks.stripPis n b)as[[ds' leaf']|]eqn:out;try discriminate.
  inversion same;exists ds',leaf';repeat split;assumption||reflexivity.
Qed.
Lemma domains:forall xs e,option_map(map eraseFVarTys)(targetPiDomsWith xs e)=
  targetPiDomsWith(map eraseFVarTys xs)(eraseFVarTys e).
Proof.
  induction xs;intro e;[reflexivity|destruct e;try reflexivity].
  change(option_map(map eraseFVarTys)(option_map(cons e1)(targetPiDomsWith xs(instantiate1 e2 a 0)))=
    option_map(cons(eraseFVarTys e1))(targetPiDomsWith(map eraseFVarTys xs)(instantiate1(eraseFVarTys e2)(eraseFVarTys a)0))).
  rewrite <-CanonicalHoleSyntax.erased_instantiate,<-(IHxs(instantiate1 e2 a 0)).
  destruct(targetPiDomsWith xs(instantiate1 e2 a 0));reflexivity.
Qed.
Theorem domains_related:forall xs ys a b,map eraseFVarTys xs=map eraseFVarTys ys->ErasedEq a b->forall ds,
  targetPiDomsWith xs a=Some ds->exists es,targetPiDomsWith ys b=Some es /\map eraseFVarTys ds=map eraseFVarTys es.
Proof.
  intros xs ys a b vars equal ds run;pose proof(domains xs a)as same;rewrite run in same;cbn[option_map]in same.
  unfold ErasedEq in equal;rewrite vars,equal,<-(domains ys b)in same.
  destruct(targetPiDomsWith ys b)as[es|]eqn:out;try discriminate;inversion same;exists es;split;assumption||reflexivity.
Qed.
End CallErasedSyntax.
Print Assumptions CallErasedSyntax.domains_related.
