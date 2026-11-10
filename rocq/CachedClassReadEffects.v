(** Class lookup/canonicalization is pure even in the cached driver.
    Indexed reads preserve the exact result and leave the cache unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceIndex
  CachedState CachedDeclarationChecks CachedBlockOps CachedBlockRecCheck CachedPureEffects CachedRecursorClassErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassReadEffects.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedPureEffects.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Ltac step:=apply binds;[|intro].
Theorem maps:forall A D(f:A->CheckCM D)(g:A->Result D),(forall a,Pure(f a)(g a))->forall xs,
  Pure(K.resultMapM f xs)(resultMapM g xs).
Proof. intros A D f g hf xs;induction xs;cbn[K.resultMapM resultMapM];[apply returns|];step;[apply hf|];step;[exact IHxs|apply returns]. Qed.
Theorem outside:forall env i us ds,Pure(K.targetOutsideInst(SourceIndex.make env)i us ds)(targetOutsideInst env i us ds).
Proof.
  intros;unfold K.targetOutsideInst,targetOutsideInst;rewrite SourceIndex.make_find.
  destruct(Env_find env i)as[ci|];[destruct ci|];try apply lifts.
  step;[apply lifts|];destruct(B.piBinders a)as[bs body];destruct body;try apply lifts;apply returns.
Qed.
Theorem major:forall env p ctors pfvs fvs mty,
  Pure(K.targetMajorOf(SourceIndex.make env)p ctors pfvs fvs mty)(targetMajorOf env p ctors pfvs fvs mty).
Proof.
  intros;unfold K.targetMajorOf,targetMajorOf;destruct(getAppFn mty);try apply lifts.
  destruct(B.findNameIdx _ _).
  - step;[apply lifts|];step;[apply lifts|];step;[apply lifts|apply returns].
  - rewrite CachedRecursorClassErasure.constructors;step;[apply lifts|];step;[apply lifts|];step;[apply lifts|];step;[apply lifts|].
    step;[apply outside|];step;[apply lifts|];step;[apply lifts|apply returns].
Qed.
End CachedClassReadEffects.
Print Assumptions CachedClassReadEffects.major.
