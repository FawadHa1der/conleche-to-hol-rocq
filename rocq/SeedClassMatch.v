(** A class matches the read-back of its own executed seed. The actual
    matcher takes its syntactic-equality branches; no completeness law
    for inference, normalization, or definitional equality is needed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceNodeReadback CallSubstitutionSyntax ClassMatchErasure CallK53Move SeedReadbackSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SeedClassMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma levels_refl:forall us,UniverseCompare.isEquivList us us=Some true.
Proof.
  induction us;[reflexivity|cbn[UniverseCompare.isEquivList];rewrite UniverseCompare.isEquiv_refl,IHus;reflexivity].
Qed.
Lemma parameters_refl:forall ops env d absM pfvs xs,
  Forall(fun x=>bvarBound x=0 /\fvarRange x<=length pfvs)xs->
  targetParamsDefEq ops env d absM pfvs xs xs=ret true.
Proof.
  intros ops env d absM pfvs xs scoped;induction scoped;[reflexivity|].
  destruct H as[closed range];cbn[targetParamsDefEq];rewrite closed,Nat.eqb_refl.
  assert((fvarRange x<=?length pfvs)=true)by(apply Nat.leb_le;exact range).
  rewrite H;cbn[andb];rewrite CallK53Move.expr_refl;exact IHscoped.
Qed.
Theorem reflexive:forall ops env p tys pfvs us args,
  Forall(fun x=>bvarBound x=0 /\fvarRange x<=length pfvs)args->
  targetClassMatch ops env p tys pfvs us args us args=ret true.
Proof. intros;unfold targetClassMatch;rewrite levels_refl;apply parameters_refl;assumption. Qed.
Theorem checked:forall ctx holes,nestHoles ctx=Some holes->
  length(ctxParams ctx)=ctxNumParams ctx->
  (forall i,i<ctxNumParams ctx->exists ty,nth_error(ctxParams ctx)i=Some(EFVar i ty))->
  forall ops env p tys major,majorOpeners major=ctxParams ctx->
  Forall(fun x=>bvarBound x=0 /\fvarRange x<=ctxNumParams ctx)(majorArgs major)->
  targetClassMatch ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)
    (keyLevels(fst(nestSeedOf ctx holes(majorInd major)(majorLevels major)(majorArgs major)(majorNumParams major))))
    (map(SourceNodeReadback.readback ctx[])
      (keyArgs(fst(nestSeedOf ctx holes(majorInd major)(majorLevels major)(majorArgs major)(majorNumParams major)))))=ret true.
Proof.
  intros ctx holes holesRun count parameters ops env p tys major openers scoped.
  pose proof(SeedReadbackSyntax.seed ctx holes holesRun count parameters(majorInd major)(majorLevels major)
    (majorArgs major)(majorNumParams major)ltac:(eapply Forall_impl;[|exact scoped];intros x[closed range];exact range))as readback.
  pose proof(ClassMatchErasure.checked ops env p tys(majorOpeners major)(majorLevels major)(majorArgs major)
    (majorLevels major)_ _ readback)as equal.
  cbn[nestSeedOf fst keyLevels keyArgs]in equal|-*;rewrite <-equal.
  apply reflexive;rewrite openers,count;exact scoped.
Qed.
End SeedClassMatch.
Print Assumptions SeedClassMatch.checked.
