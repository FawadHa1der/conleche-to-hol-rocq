(** Actual cached block operations and their link to the already proved
    indexed declaration checks; no pure-operation specialization is used. *)
From ConLeche Require Import Syntax BlockInstall SourceCheckerSplit SourceIndex CachedState CachedCoreCalls
  CachedBinderInference CachedDeclarationChecks CachedIndexedValues CachedBlockOps CachedBlockInstall CachedGuards.
Unset Implicit Arguments.
Module CachedBlockQueries.
Import BlockInstallation CachedState CachedDeclarationChecks.
Definition operations r:=CachedBlockOps.mkOps(fun _=>CachedCoreCalls.infer r)(fun _=>CachedCoreCalls.defeq r)
  (fun _=>CachedBinderInference.ensureSortI r)(fun _=>CachedCoreCalls.whnf r).
Lemma prefix:forall A B C(x:Result A)(f:A->Result B)(k:B->CheckCM C),
  bindC(lift(bind x f))k=bindC(lift x)(fun a=>bindC(lift(f a))k).
Proof. intros A B C[err|a]f k;reflexivity. Qed.
Theorem constant:forall r fe cv s,
  CachedBlockInstall.checkConstantVal(operations r)fe cv s=CachedIndexedValues.constant r fe cv s.
Proof.
  intros;unfold CachedBlockInstall.checkConstantVal,CachedIndexedValues.constant,CachedIndexedValues.header.
  repeat rewrite prefix.
  unfold CachedBlockOps.guard,CachedBlockOps.ret,operations;cbn[CachedBlockOps.opInfer CachedBlockOps.opEnsureSort].
  unfold typeI,bindC,lift;repeat match goal with
    |-context[guard ?b ?kind ?site]=>destruct b;cbn[guard bind ret fst snd];try reflexivity
  end.
  destruct(CachedCoreCalls.infer r 0(cv_type cv)s)as[err|[t post]];[reflexivity|].
  destruct(CachedBinderInference.ensureSortI r 0 t post)as[err|[u out]];reflexivity.
Qed.
Theorem pure_environment:forall r env cv s,
  CachedBlockInstall.checkConstantVal(operations r)(SourceIndex.make env)cv s=constantI r env cv s.
Proof.
  intros;rewrite constant;unfold CachedIndexedValues.constant,constantI.
  rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env));reflexivity.
Qed.
End CachedBlockQueries.
Print Assumptions CachedBlockQueries.constant.
