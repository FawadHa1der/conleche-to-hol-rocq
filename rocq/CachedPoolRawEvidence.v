(** Actual raw result arrays retain the evidence constructed by workers through
    indexed merging and ordered collection. No certification input is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence CachedPoolWorker CachedPoolResults ExportRoundsSet.
Import ListNotations CachedPoolWorker.
Unset Implicit Arguments.
Module CachedPoolRawEvidence.
Definition Slot mode fe pcs(r:option(CachedPending.Result nat)):=match r with None=>True|Some r=>Checked mode fe pcs r end.
Definition Table mode fe pcs:=Forall(Slot mode fe pcs).
Lemma initial_table mode fe pcs n:Table mode fe pcs(repeat None n).
Proof. induction n;cbn[repeat];[constructor|constructor;[exact I|exact IHn]]. Qed.
Lemma set_forall A(P:A->Prop)xs:forall i v,Forall P xs->P v->Forall P(ExportRoundsSet.set A xs i v).
Proof.
 induction xs as[|x xs IH];intros[|i]v Before Value;cbn[ExportRoundsSet.set];try constructor;inversion Before;subst;auto.
Qed.
Lemma rows mode fe pcs rs:forall tab,Good mode fe pcs rs->Table mode fe pcs tab->
 Table mode fe pcs(fold_left(CachedPoolResults.put(CachedPending.Result nat))rs tab).
Proof.
 induction rs as[|[k r]rs IH];intros tab Good Before;cbn[fold_left];[exact Before|].
 inversion Good;subst;apply IH;[assumption|].
 apply set_forall;assumption.
Qed.
Theorem merge mode fe pcs groups:forall tab,Forall(Good mode fe pcs)groups->Table mode fe pcs tab->
 Table mode fe pcs(CachedPoolResults.merge(CachedPending.Result nat)tab groups).
Proof.
 induction groups as[|rs groups IH];intros tab Good Before;cbn[CachedPoolResults.merge];[exact Before|].
 inversion Good;subst;apply IH;[assumption|apply rows;assumption].
Qed.
Lemma collect_checked mode fe pcs rest:forall j tab,
 (forall i pc,nth_error rest i=Some pc->nth_error pcs(j+i)=Some pc)->Table mode fe pcs tab->
 CachedPending.collect rest tab j=inr tt->Forall(fun pc=>CachedPending.fresh mode fe pc=inr tt)rest.
Proof.
 induction rest as[|pc rest IH];intros j tab Positions Good Collected;[constructor|].
 destruct tab as[|[[err|k]|]tab];try discriminate.
 change((if k=?j then CachedPending.collect rest tab(S j)else inl(CachedPending.WrongRecord(CachedPending.position pc)j k))=inr tt)in Collected.
 destruct(k=?j)eqn:Index;[|discriminate];apply Nat.eqb_eq in Index;subst k.
 inversion Good as[|entry tail Head Tail];subst;constructor.
 - unfold Slot,Checked,CachedRecordEvidence.GroupChecked in Head.
   pose proof(Positions 0 pc eq_refl)as Found;rewrite Nat.add_0_r in Found;rewrite Found in Head;exact Head.
 - apply IH with(j:=S j)(tab:=tab);[|exact Tail|exact Collected].
   intros i p Found;replace(S j+i)with(j+S i)by lia;exact(Positions(S i)p Found).
Qed.
Theorem accepted mode fe pcs groups:Forall(Good mode fe pcs)groups->
 CachedPending.collect pcs(CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))groups)0=inr tt->
 CachedPending.walk mode fe pcs=inr tt.
Proof.
 intros Groups Accepted;apply CachedPending.walk_success.
 assert(Table mode fe pcs(CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))groups)).
 {apply merge;[exact Groups|apply initial_table]. }
 pose proof(collect_checked mode fe pcs pcs 0 _(fun _ _ H=>H)H Accepted)as All.
 apply Forall_forall;intros pc Member;apply CachedPending.fresh_success.
 apply Forall_forall with(x:=pc)in All;assumption.
Qed.
End CachedPoolRawEvidence.
Print Assumptions CachedPoolRawEvidence.accepted.
