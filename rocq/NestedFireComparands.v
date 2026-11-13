(** The actual auxiliary firing comparator uses exactly the generated
    closed prefix pins, instantiated by the caller's available prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockRecursor IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFireComparands.
Import BlockInstallation BlockRecursors.
Theorem pins:forall rule major rp args ks us ctorLps,
  rr_fire rule=auxRuleFire major rp->rp<=length args->
  snd(IotaExecution.recFireComparands rule ks us ctorLps args rp)=
    map(fun e=>IotaExecution.instSpine(firstn rp args)(length(firstn rp args)-1)
      (instantiateLevels ks us(abstractPrefix(length(firstn rp args))0 e)))(majorArgs major).
Proof.
  intros rule major rp args ks us ctorLps fire enough;unfold IotaExecution.recFireComparands;rewrite fire.
  cbn[auxRuleFire snd];rewrite map_map,length_firstn,Nat.min_l by exact enough;reflexivity.
Qed.
End NestedFireComparands.
Print Assumptions NestedFireComparands.pins.
