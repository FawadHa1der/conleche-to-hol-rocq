(** Worker rows and values waiting for publication come only from the
    actual rich fresh check of their claimed record. This invariant keeps
    diagnostic text available across the scheduler erasure. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import CachedPending ExportRoundsSet SourceDiagnosticPoolResults SourceDiagnosticPoolInterleaving.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolRows.
Import SourceDiagnosticPoolInterleaving.
Lemma set_forall A(P:A->Prop)xs:forall k value,Forall P xs->P value->Forall P(ExportRoundsSet.set A xs k value).
Proof.
 induction xs as[|x xs IH];intros[|k]value All Good;cbn[ExportRoundsSet.set];try constructor;auto;
 inversion All;subst;auto.
Qed.
Section Rows.
Variables(core:SourceIndex.SourceIndex.Indexed->SourceDiagnosticCore.SourceDiagnosticCore.CoreFns)
 (fe:SourceIndex.SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition Row(pair:nat*SourceDiagnosticFailure.SourceDiagnosticFailure.Result nat):Prop:=
 exists pc,nth_error pcs(fst pair)=Some pc /\ snd pair=SourceDiagnosticPoolResults.worker core fe(fst pair)pc.
Definition WorkerGood t:=Forall Row(rows t) /\ match phase t with
 |Computed k _ result|Published k _ result=>Row(k,result)|_=>True end.
Definition Good s:=Forall WorkerGood(workers s).
Theorem initial_good count:Good(initial count(length pcs)).
Proof. unfold Good,initial;cbn[workers];induction count;cbn[repeat];constructor;[split;constructor|assumption]. Qed.
Lemma worker_at s w t:Good s->nth_error(workers s)w=Some t->WorkerGood t.
Proof. intros All Found;apply Forall_forall with(x:=t)in All;[exact All|eapply nth_error_In;exact Found]. Qed.
Theorem tick_good s w out:Good s->tick core fe pcs w s=Some out->Good out.
Proof.
 intros All Run;unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct(worker_at s w t All At)as[Rows Pending].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run,Rows,Pending.
 destruct stage as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - inversion Run;subst out;unfold Good;cbn[update workers];apply set_forall;[exact All|split;[exact Rows|exact I]].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;unfold Good;cbn[workers];
   apply set_forall;[exact All|split;[exact Rows|exact I]|exact All|split;[exact Rows|exact I]].
 - inversion Run;subst out;unfold Good;cbn[update workers];apply set_forall;[exact All|split;[exact Rows|exact I]].
 - destruct(nth_error pcs k)as[pc|]eqn:Found;[|discriminate].
   destruct(k<?observed);inversion Run;subst out;unfold Good;cbn[update workers];apply set_forall;try exact All.
   + split;[exact Rows|exists pc;split;[exact Found|reflexivity]].
   + split;[exact Rows|exact I].
 - inversion Run;subst out;unfold Good;cbn[workers];apply set_forall;[exact All|split;[exact Rows|exact Pending]].
 - inversion Run;subst out;unfold Good;cbn[update workers];apply set_forall;[exact All|].
   split;[cbn[rows];apply Forall_app;split;[exact Rows|constructor;[exact Pending|constructor]]|exact I].
Qed.
Theorem runs_good s out:Runs core fe pcs s out->Good s->Good out.
Proof. intro Run;induction Run;intro Invariant;[exact Invariant|apply IHRun;eapply tick_good;eassumption]. Qed.
Theorem groups_good s:Good s->forall rs,In rs(groups s)->Forall Row rs.
Proof.
 intros Invariant rs Inside;unfold groups in Inside;apply in_rev in Inside;apply in_map_iff in Inside.
 destruct Inside as[t[Rows Member]];subst rs;apply Forall_forall with(x:=t)in Invariant;[exact(proj1 Invariant)|exact Member].
Qed.
End Rows.
End SourceDiagnosticPoolRows.
Print Assumptions SourceDiagnosticPoolRows.runs_good.
