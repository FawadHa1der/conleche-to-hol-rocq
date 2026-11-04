(** Indexed resolution guards on field and index lists, with the exact
    source traversal of free-variable annotations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedGuards.
Unset Implicit Arguments.
Module CachedGuardLists.
Import BlockInstallation.
Theorem expressions:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n)->forall xs,
  forallb(CachedGuards.constsResolveFP fe)xs=forallb(constsResolve env)xs.
Proof.
  intros fe env he xs;induction xs;[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds fe env he),IHxs;reflexivity.
Qed.
Theorem annotations:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n)->forall xs,
  forallb(fun x=>CachedGuards.constsResolveFP fe(fvarTypeD x))xs=forallb(fun x=>constsResolve env(fvarTypeD x))xs.
Proof.
  intros fe env he xs;induction xs;[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds fe env he),IHxs;reflexivity.
Qed.
End CachedGuardLists.
