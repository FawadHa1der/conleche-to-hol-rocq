(** Exact source optimized spine substitution and Pi-residual consumption.
    The bvar accumulator flush is expanded by one step, so recursion is
    structural on the argument list; its source reentry equation is proved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall IotaExecution ListInstantiation BulkFold
  CachedBulk CachedPrimitiveSyntax CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedTelescopeSyntax.
Import BlockInstallation CachedState ListInstantiation.
Lemma chain_snoc:forall xs e v d,BulkFold.chain e(xs++[v])d=
  BulkFold.chain(instantiate1 e v(d+length xs))xs d.
Proof.
  induction xs as[|x xs ih];intros e v d;cbn[app BulkFold.chain length].
  - rewrite Nat.add_0_r;reflexivity.
  - rewrite ih;replace(S d+length xs)with(d+S(length xs))by lia;reflexivity.
Qed.
Theorem spine_chain:forall args e d,IotaExecution.instSpine args(d+length args-1)e=BulkFold.chain e(rev args)d.
Proof.
  induction args as[|a args ih];intros e d;[reflexivity|].
  cbn[length];replace(d+S(length args)-1)with(d+length args)by lia.
  cbn[IotaExecution.instSpine rev];rewrite ih,chain_snoc,length_rev;reflexivity.
Qed.
Fixpoint instSpineChainC args t e:=match args with
  |[]=>e|a::args=>instSpineChainC args(t-1)(CachedPrimitiveSyntax.instantiate1P a e t)end.
Lemma chainC_correct:forall args t e,instSpineChainC args t e=IotaExecution.instSpine args t e.
Proof. induction args;intros;[reflexivity|cbn[instSpineChainC IotaExecution.instSpine];rewrite CachedPrimitiveSyntax.instantiate_correct,IHargs;reflexivity]. Qed.
Definition instSpineC args t e:=if Nat.eqb(length args)(t+1)then CachedBulk.instantiateListC e(rev args)0 else instSpineChainC args t e.
Theorem spine_correct:forall args t e,instSpineC args t e=IotaExecution.instSpine args t e.
Proof.
  intros args t e;unfold instSpineC;destruct(Nat.eqb(length args)(t+1))eqn:he.
  - apply Nat.eqb_eq in he;rewrite CachedBulk.instantiateList_correct,BulkFold.chain_correct.
    rewrite <-spine_chain;replace(0+length args-1)with t by lia;reflexivity.
  - apply chainC_correct.
Qed.
Fixpoint piResidualAcc acc e args:=match args with
  |[]=>Some(CachedBulk.instantiateListC e acc 0)
  |a::args=>match e with
    |EForall _ body=>piResidualAcc(a::acc)body args
    |EBVar _=>match acc with
      |[]=>None
      |_::_=>match CachedBulk.instantiateListC e acc 0 with
        |EForall _ body=>piResidualAcc[a]body args|_=>None end end
    |_=>None end end.
Theorem bvar_reentry:forall acc i a args,acc<>[] ->
  piResidualAcc acc(EBVar i)(a::args)=piResidualAcc[](CachedBulk.instantiateListC(EBVar i)acc 0)(a::args).
Proof.
  intros[|x acc]i a args h;[contradiction|].
  cbn[piResidualAcc];destruct(CachedBulk.instantiateListC(EBVar i)(x::acc)0);reflexivity.
Qed.
Theorem residual_acc_correct:forall args acc e,
  piResidualAcc acc e args=IotaExecution.piResidual(instantiateList e acc 0)args.
Proof.
  induction args as[|a args ih];intros acc e.
  - cbn[piResidualAcc IotaExecution.piResidual];rewrite CachedBulk.instantiateList_correct;reflexivity.
  - destruct e.
    + destruct acc as[|v acc].
      * reflexivity.
      * cbn[piResidualAcc];rewrite CachedBulk.instantiateList_correct.
        destruct(instantiateList(EBVar n)(v::acc)0)eqn:hi;try reflexivity.
        cbn[IotaExecution.piResidual];rewrite ih,BulkFold.cons;reflexivity.
    + rewrite BulkFold.fvar_node;reflexivity.
    + rewrite BulkFold.sort_node;reflexivity.
    + rewrite BulkFold.const_node;reflexivity.
    + rewrite instantiateList_app;reflexivity.
    + rewrite instantiateList_lam;reflexivity.
    + rewrite BulkFold.forall_node;cbn[piResidualAcc IotaExecution.piResidual].
      rewrite ih,BulkFold.cons;reflexivity.
    + rewrite BulkFold.let_node;reflexivity.
    + rewrite BulkFold.literal_node;reflexivity.
    + rewrite BulkFold.proj_node;reflexivity.
Qed.
Definition piResidualC e args:=piResidualAcc[]e args.
Theorem residual_correct:forall e args,piResidualC e args=IotaExecution.piResidual e args.
Proof. intros;apply residual_acc_correct. Qed.
Definition instSpineM args t e:=retC(instSpineC args t e).
Definition piResidualM e args:=retC(piResidualC e args).
End CachedTelescopeSyntax.
Print Assumptions CachedTelescopeSyntax.spine_correct.
Print Assumptions CachedTelescopeSyntax.residual_correct.
