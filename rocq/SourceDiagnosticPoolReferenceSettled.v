(** Quiescent boundaries used to construct a finite reference-level
    schedule. Arbitrary interleavings are covered separately by refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceFrames
 SourceRefAtomicFacts SourceRefProtocol SourceDiagnosticPoolInterleaving ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceSettled.
Import SourceDiagnosticPoolReferences.
Module A:=SourceRefAtomicFacts.
Definition PlainWorker t:=exists p,control t=Plain p.
Definition Settled s:=Good s /\ A.AllQuiet(nextRef s) /\ A.AllQuiet(limitRef s) /\ Forall PlainWorker(workers s).
Lemma fields_good c l nr lr ts:R.Good c nr->R.Good l lr->A.AllQuiet nr->A.AllQuiet lr->
 Forall PlainWorker ts->Good(mkState c l nr lr ts).
Proof.
 intros Next Limit NQuiet LQuiet All;split;[exact Next|split;[exact Limit|]].
 intros w t At;cbn[workers]in At.
 assert(PlainT:PlainWorker t)by(apply Forall_forall with(x:=t)in All;[exact All|eapply nth_error_In;exact At]).
 destruct PlainT as[p Control];unfold Linked,NextCall,LimitCall,ControlOk;rewrite Control.
 split;[apply NQuiet|split;[apply LQuiet|exact I]].
Qed.
Lemma assembled c l nr lr ts:R.Good c nr->R.Good l lr->A.AllQuiet nr->A.AllQuiet lr->
 Forall PlainWorker ts->Settled(mkState c l nr lr ts).
Proof.
 intros Next Limit NQuiet LQuiet All;split;[apply fields_good;assumption|split;[exact NQuiet|split;[exact LQuiet|exact All]]].
Qed.
Lemma plain_set ts:forall w next,Forall PlainWorker ts->PlainWorker next->Forall PlainWorker(ExportRoundsSet.set Worker ts w next).
Proof.
 induction ts as[|t ts IH];intros[|w]next All New;cbn[ExportRoundsSet.set];try constructor;auto.
 - inversion All;assumption.
 - inversion All;assumption.
 - inversion All;eapply IH;eauto.
Qed.
Theorem initial count n:Settled(initial count n).
Proof.
 apply assembled;try apply R.initial_good;try apply A.initial_quiet.
 induction count;constructor;[exists P.Idle;reflexivity|exact IHcount].
Qed.
Theorem full_cells s:Settled s->R.cell(nextRef s)=Some(cursorShadow s) /\ R.cell(limitRef s)=Some(limitShadow s).
Proof.
 intros[[Next[Limit _]][NQuiet[LQuiet _]]];split;apply A.filled;assumption.
Qed.
Theorem worker_plain s w t:Settled s->nth_error(workers s)w=Some t->PlainWorker t.
Proof.
 intros[_[_[_ All]]]At;apply Forall_forall with(x:=t)in All;[exact All|eapply nth_error_In;exact At].
Qed.
End SourceDiagnosticPoolReferenceSettled.
Print Assumptions SourceDiagnosticPoolReferenceSettled.initial.
Print Assumptions SourceDiagnosticPoolReferenceSettled.full_cells.
