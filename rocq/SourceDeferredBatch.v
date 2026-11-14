(** Complete checked slot batches advance constant and raw-table views. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredBase SourceDeferredSlots SourceDeferredCounter SourceDeferredAgreement.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredBatch.
Definition names L n:=existsb(fun ci=>Name_eqb(ci_name ci)n)L.
Theorem constants hash B slots Q L:forall fe,BaseInj hash B->SourceIndexBelow.Below fe->SourceDeferredAgreement.Constants hash B slots fe->
 SourceDeferredSlots.slotsOk hash B slots Q(SourceIndex.visibleBelow fe)L=true->SourceDeferredAgreement.Constants hash B slots(SourceIndexDelta.pushAll L fe).
Proof.
 induction L as[|ci L IH];intros fe Injective Below Agrees Checked;[exact Agrees|].
 cbn[SourceDeferredSlots.slotsOk]in Checked;apply andb_true_iff in Checked as[Head Tail].
 apply IH;[exact Injective|apply SourceIndexBelow.push;exact Below|eapply SourceDeferredAgreement.push;eassumption|exact Tail].
Qed.
Theorem raw_tables hash B slots Q L:forall v,BaseInj hash B->SourceDeferredSlots.slotsOk hash B slots Q v L=true->forall n,
 findTable hash B slots(v+length L)n=if names L n then lastTable n Q else findTable hash B slots v n.
Proof.
 induction L as[|ci L IH];intros v Injective Checked n.
 - rewrite Nat.add_0_r;reflexivity.
 - cbn[SourceDeferredSlots.slotsOk]in Checked;apply andb_true_iff in Checked as[Head Tail].
   change(findTable hash B slots(v+S(length L))n=if Name_eqb(ci_name ci)n||names L n then lastTable n Q else findTable hash B slots v n).
   replace(v+S(length L))with(S v+length L)by lia.
   rewrite(IH(S v)Injective Tail n),(SourceDeferredCounter.table_step hash B slots v ci Q Injective Head n).
   destruct(Name_eqb(ci_name ci)n),(names L n);reflexivity.
Qed.
Theorem prior_hidden hash B slots Q L v n:SourceDeferredSlots.slotsOk hash B slots Q v L=true->names L n=true->findTable hash B slots v n=None.
Proof.
 intros Checked Named;apply existsb_exists in Named as[ci[Member Equal]];apply Name_eqb_eq in Equal;subst n.
 apply In_nth_error in Member as[i At].
 destruct(SourceDeferredSlots.slots_at hash B slots Q L v i ci Checked At)as[k[j[Base Rest]]].
 unfold findTable;rewrite Base;assert(Hidden:(v+i<?v)=false)by(apply Nat.ltb_ge;lia);rewrite Hidden;reflexivity.
Qed.
End SourceDeferredBatch.
Print Assumptions SourceDeferredBatch.constants.
Print Assumptions SourceDeferredBatch.raw_tables.
