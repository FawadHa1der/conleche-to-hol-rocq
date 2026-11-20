(** Rich checkRecordResult and collectChecks retain the actual first
    failing check's message and fold position. This is the shared collector
    for the pool; missing/wrong slots remain source internal errors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedExecutable SourceDiagnosticCore
 SourceDiagnosticFailure SourceDiagnosticCheckFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolResults.
Module F:=SourceDiagnosticFailure.
Module C:=SourceDiagnosticCheckFold.
Definition worker core fe k pc:F.Result nat:=match C.fresh core fe pc with
 |inl error=>inl error|inr _=>inr k end.
Fixpoint collect(pcs:list CachedPending.Pending)(tab:list(option(F.Result nat)))j:F.Result unit:=match pcs with
 |[]=>inr tt|pc::rest=>match tab with
 |Some(inr k)::tail=>if k=?j then collect rest tail(S j)else inl(F.WrongRecord(CachedPending.position pc)j k)
 |Some(inl error)::_=>inl error|_=>inl(F.MissingRecord(CachedPending.position pc)j)end end.
Fixpoint results core fe pcs j:=match pcs with
 |[]=>[]|pc::rest=>Some(worker core fe j pc)::results core fe rest(S j)end.
Theorem exact core fe pcs:forall j,collect pcs(results core fe pcs j)j=C.walk core fe pcs.
Proof.
 induction pcs as[|pc rest IH];intro j;[reflexivity|].
 cbn[results collect C.walk];unfold worker;destruct(C.fresh core fe pc)as[error|[]];
 [reflexivity|rewrite Nat.eqb_refl;apply IH].
Qed.
Theorem collect_erasure pcs:forall tab j,F.eraseResult(collect pcs tab j)=
 CachedPending.collect pcs(map(option_map(@F.eraseResult nat))tab)j.
Proof.
 induction pcs as[|pc rest IH];intros tab j;[reflexivity|].
 destruct tab as[|[[error|k]|]tail];cbn[collect map option_map F.eraseResult CachedPending.collect];try reflexivity.
 destruct(k=?j);[apply IH|reflexivity].
Qed.
Theorem worker_erasure mode core fe k pc:
 (forall view,SourceDiagnosticCore.Related(core view)(CachedExecutable.core mode view))->
 F.eraseResult(worker core fe k pc)=CachedPending.worker mode fe k pc.
Proof.
 intro Related;unfold worker,CachedPending.worker.
 rewrite <-(C.fresh_erasure mode core Related fe pc);destruct(C.fresh core fe pc);reflexivity.
Qed.
Theorem first_failure core fe before pc after error:
 Forall(fun p=>C.fresh core fe p=inr tt)before->C.fresh core fe pc=inl error->
 C.walk core fe(before++pc::after)=inl error.
Proof.
 induction before as[|p before IH];intros Earlier Failed;[cbn[app C.walk];rewrite Failed;reflexivity|].
 inversion Earlier;subst;cbn[app C.walk];rewrite H1;apply IH;assumption.
Qed.
End SourceDiagnosticPoolResults.
Print Assumptions SourceDiagnosticPoolResults.exact.
Print Assumptions SourceDiagnosticPoolResults.collect_erasure.
