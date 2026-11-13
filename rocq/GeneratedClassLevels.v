(** The checked generated signature declares precisely the universe names
    observed by a returned class and its closed parameter readings. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping
  GeneratedRecursorLevels GeneratedMotiveReading DatumDeclaredLevels FlatTeleAcc SourceSpines.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassLevels.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma apps:forall args f ks,allLevelParamsDefined ks(mkAppN f args)=true<->
  allLevelParamsDefined ks f=true /\ Forall(fun a=>allLevelParamsDefined ks a=true)args.
Proof.
  induction args as[|a args ih];intros f ks;cbn[mkAppN].
  - split;[intro h;split;[exact h|constructor]|intros[h _];exact h].
  - rewrite ih;cbn[allLevelParamsDefined];rewrite andb_true_iff;split.
    + intros[[hf ha]ht];split;[exact hf|constructor;assumption].
    + intros[hf ht];inversion ht;subst;auto.
Qed.
Theorem generated:forall g c ty ks,classGenRecTy g c=Some ty->allLevelParamsDefined ks ty=true->
  Forall(fun u=>Level_allParamsDefined ks u=true)(majorLevels(nth c(genClasses g)defaultMajor)) /\
  forall d,Forall(fun a=>allLevelParamsDefined ks(readAt d a)=true)(majorArgs(nth c(genClasses g)defaultMajor)).
Proof.
  intros g c ty ks generated declared;unfold classGenRecTy in generated.
  destruct(genMajor g c(length(genPrefix g)))as[[ifs major]|]eqn:hm;try discriminate.
  inversion generated;subst ty.
  pose proof(GeneratedRecursorLevels.telescope_fields _ _ ks 0
    (DatumDeclaredLevels.close_defined _ ks 0 0 declared)0)as fields.
  assert(last:In(readAt(length(genPrefix g++map fvarTypeD ifs))major)
    (FlatTelescopeAccessibility.readFields 0((genPrefix g++map fvarTypeD ifs)++[major]))).
  { rewrite GeneratedRecursorLevels.readFields_append;apply in_or_app;right;cbn;auto. }
  rewrite app_assoc in fields;specialize(fields _ last).
  unfold readAt in fields;rewrite GeneratedRecursorLevels.close_same in fields.
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hm)as[tail[leaf[_[_ shape]]]].
  rewrite shape,SourceSpines.reading in fields;apply apps in fields as[levels params].
  split.
  - change(forallb(Level_allParamsDefined ks)(majorLevels(nth c(genClasses g)defaultMajor))=true)in levels.
    apply Forall_forall;intros u member;rewrite forallb_forall in levels;exact(levels u member).
  - intros d;apply Forall_forall;intros a member;unfold readAt;rewrite GeneratedRecursorLevels.close_same.
    rewrite Forall_forall in params;apply params,in_map,in_or_app;left;exact member.
Qed.
End GeneratedClassLevels.
Print Assumptions GeneratedClassLevels.generated.
