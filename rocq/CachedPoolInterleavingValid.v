(** Values waiting for publication are precisely the fresh source checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import CachedPoolInterleaving ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingValid.
Import CachedPoolInterleaving.
Lemma set_valid (P:Worker->Prop) ts:forall w next,Forall P ts->P next->
 Forall P(ExportRoundsSet.set Worker ts w next).
Proof.
 induction ts as[|t ts IH];intros[|w]next All New;cbn[ExportRoundsSet.set];try constructor;auto.
 - inversion All;assumption.
 - inversion All;assumption.
 - inversion All;eapply IH;eauto.
Qed.
Lemma initial_valid mode fe pcs count:valid mode fe pcs(initial count(length pcs)).
Proof.
 unfold valid,initial;cbn[workers];induction count;cbn[repeat];constructor;[exact I|assumption].
Qed.
Lemma worker_valid mode fe pcs s w t:valid mode fe pcs s->nth_error(workers s)w=Some t->validWorker mode fe pcs t.
Proof.
 intros All Found;apply Forall_forall with(x:=t)in All;[exact All|eapply nth_error_In;exact Found].
Qed.
Theorem tick_valid mode fe pcs s w out:valid mode fe pcs s->tick mode fe pcs w s=Some out->valid mode fe pcs out.
Proof.
 intros All Run;unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(worker_valid mode fe pcs s w t All At)as Old.
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run;unfold validWorker in Old;cbn[phase]in Old.
 destruct stage as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - inversion Run;subst out;unfold valid;cbn[update workers];apply set_valid;[exact All|exact I].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;unfold valid;cbn[workers];apply set_valid;[exact All|exact I|exact All|exact I].
 - inversion Run;subst out;unfold valid;cbn[update workers];apply set_valid;[exact All|exact I].
 - destruct(nth_error pcs k)as[pc|]eqn:Found;[|discriminate].
   destruct(k<?observed)eqn:Guard;inversion Run;subst out;unfold valid;cbn[update workers];apply set_valid;try exact All.
   + exists pc;repeat split;auto.
   + exact I.
 - inversion Run;subst out;unfold valid;cbn[workers];apply set_valid;[exact All|exact Old].
 - inversion Run;subst out;unfold valid;cbn[update workers];apply set_valid;[exact All|exact I].
Qed.
Theorem runs_valid mode fe pcs s out:Runs mode fe pcs s out->valid mode fe pcs s->valid mode fe pcs out.
Proof. intro Trace;induction Trace;intro Good;[exact Good|apply IHTrace;eapply tick_valid;eauto]. Qed.
End CachedPoolInterleavingValid.
Print Assumptions CachedPoolInterleavingValid.runs_valid.
