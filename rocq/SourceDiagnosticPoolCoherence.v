(** Rich diagnostics can be recovered from actual computed worker rows
    without assuming that error erasure is injective. Missing entries are
    permitted: a successful completed scheduler proves they are not read. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import CachedPending SourceDiagnosticFailure SourceDiagnosticCheckFold SourceDiagnosticPoolResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolCoherence.
Module F:=SourceDiagnosticFailure.
Module C:=SourceDiagnosticCheckFold.
Module R:=SourceDiagnosticPoolResults.
Definition Ordinary{A}(result:F.Result A):Prop:=match result with
 |inl(F.WrongRecord _ _ _)|inl(F.MissingRecord _ _)|inl(F.AndPinFailure _)=>False|_=>True end.
Definition CachedOrdinary{A}(result:CachedPending.Result A):Prop:=match result with
 |inl(CachedPending.WrongRecord _ _ _)|inl(CachedPending.MissingRecord _ _)|inl(CachedPending.AndPinFailure _)=>False|_=>True end.
Theorem ordinary_erasure A(result:F.Result A):Ordinary result<->CachedOrdinary(F.eraseResult result).
Proof. destruct result as[[error pos|pos slot actual|pos slot|pos]|value];reflexivity. Qed.
Theorem walk_ordinary core fe pcs:Ordinary(C.walk core fe pcs).
Proof.
 induction pcs as[|pc rest IH];[exact I|].
 cbn[C.walk];unfold C.fresh;destruct(C.pending core fe pc CachedState.CachedState.empty);[exact I|exact IH].
Qed.
Fixpoint Sound core fe(pcs:list CachedPending.Pending)(tab:list(option(F.Result nat)))j:Prop:=match pcs,tab with
 |pc::rest,Some value::tail=>value=R.worker core fe j pc /\ Sound core fe rest tail(S j)
 |_::rest,None::tail=>Sound core fe rest tail(S j)|_,_=>True end.
Theorem collected core fe pcs:forall tab j,Sound core fe pcs tab j->Ordinary(R.collect pcs tab j)->
 R.collect pcs tab j=C.walk core fe pcs.
Proof.
 induction pcs as[|pc rest IH];intros tab j Coherent Good;[reflexivity|].
 destruct tab as[|[value|]tail];[contradiction| |contradiction].
 destruct Coherent as[Value Later];unfold R.worker in Value.
 destruct(C.fresh core fe pc)as[error|[]]eqn:Checked;subst value;cbn[R.collect C.walk];rewrite Checked;[reflexivity|].
 rewrite Nat.eqb_refl;apply IH;[exact Later|].
 cbn[R.collect]in Good;rewrite Nat.eqb_refl in Good;exact Good.
Qed.
Theorem from_erased_completion core fe pcs tab j:
 Sound core fe pcs tab j->
 F.eraseResult(R.collect pcs tab j)=F.eraseResult(C.walk core fe pcs)->
 R.collect pcs tab j=C.walk core fe pcs.
Proof.
 intros Coherent Erased;apply collected;[exact Coherent|apply ordinary_erasure;rewrite Erased].
 apply ordinary_erasure;apply walk_ordinary.
Qed.
End SourceDiagnosticPoolCoherence.
Print Assumptions SourceDiagnosticPoolCoherence.from_erased_completion.
