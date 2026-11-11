(** Canonical groups may enumerate the same members in different orders.
    Whole-application replacement respects a subsequent simultaneous
    variable replacement when matching nodes and their images agree. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module NestedReplacementCongruence.
Import BlockInstallation BlockPositivity.
Section Replacements.
Variables(f g:Name->list Level->option Expr)(s t:nat->option Expr)(b k d:nat).
Hypothesis hits:forall c us,isSome(f c us)=isSome(g c us).
Hypothesis images:forall c us x y,f c us=Some x->g c us=Some y->replaceFVars s x=replaceFVars t y.
Hypothesis variables:forall i,i<d->s i=t i.
Lemma node:forall e,
  (forall x,appHole f b k e=Some x->exists y,appHole g b k e=Some y/\replaceFVars s x=replaceFVars t y)/\
  (appHole f b k e=None->appHole g b k e=None).
Proof.
  intro e;unfold appHole;destruct(phApp b e k)as[[c us]|];cbn[optionBind fst snd].
  - pose proof(hits c us)as same;destruct(f c us)as[x|]eqn:fx, (g c us)as[y|]eqn:gy;cbn[isSome]in same;try discriminate.
    + split;[intros z equal;inversion equal;subst;exists y;split;[reflexivity|eapply images;eauto]|discriminate].
    + split;[discriminate|reflexivity].
  - split;[discriminate|reflexivity].
Qed.
Theorem replaced:forall e,fvarRange e<=d->
  replaceFVars s(replaceApps f b k e)=replaceFVars t(replaceApps g b k e).
Proof.
  induction e;intro bound;cbn[fvarRange]in bound;try reflexivity.
  - cbn[replaceApps replaceFVars];rewrite variables by lia;reflexivity.
  - destruct(node(EConst n l))as[hit miss];cbn[replaceApps].
    destruct(appHole f b k(EConst n l))as[x|]eqn:found.
    + destruct(hit x eq_refl)as[y[other equal]];rewrite other;exact equal.
    + rewrite(miss eq_refl);reflexivity.
  - destruct(node(EApp e1 e2))as[hit miss];cbn[replaceApps].
    destruct(appHole f b k(EApp e1 e2))as[x|]eqn:found.
    + destruct(hit x eq_refl)as[y[other equal]];rewrite other;exact equal.
    + rewrite(miss eq_refl);cbn[replaceFVars];rewrite IHe1,IHe2 by lia;reflexivity.
  - cbn[replaceApps replaceFVars];rewrite IHe1,IHe2 by lia;reflexivity.
  - cbn[replaceApps replaceFVars];rewrite IHe1,IHe2 by lia;reflexivity.
  - cbn[replaceApps replaceFVars];rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - cbn[replaceApps replaceFVars];rewrite IHe by exact bound;reflexivity.
Qed.
End Replacements.
End NestedReplacementCongruence.
Print Assumptions NestedReplacementCongruence.replaced.
