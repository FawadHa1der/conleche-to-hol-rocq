(** goodB can only force already-published slots. Equality with the actual
    prediction counter bounds every accepted slot lookup; failed guards
    force none. The result-width premise is discharged by actual checking. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseSlotBounds SourcePromiseCommitQueries SourcePromiseSlotProgram
 SourcePredictionPast SourcePredictionCounters SourcePredictionAssembly SourcePublishedCommit SourcePromiseFinePhase
 SourceDeferredBase SourceInstallSkel SourceSkelCounters SourceDiagnosticResult SourceRecordInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCommitReadBounds.
Lemma andThen bound first second:
 SourcePromiseSlotBounds.Bounded bool bound first->SourcePromiseSlotBounds.Bounded bool bound second->
 SourcePromiseSlotBounds.Bounded bool bound(SourcePromiseCommitQueries.andThen first second).
Proof.
 intros First Second;unfold SourcePromiseCommitQueries.andThen;apply SourcePromiseSlotBounds.bind;[exact First|intro answer;destruct answer;exact Second||exact I].
Qed.
Lemma next_prefix ds:forall key d,nth_error ds key=Some d->
 SourceSkelCounters.predictedEnd(firstn(S key)ds)0=SourceSkelCounters.predictedEnd(firstn key ds)0+length(SourceInstallSkel.predictSlots d).
Proof.
 induction ds as[|head ds IH];intros[|key]d At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst head;reflexivity.
 - cbn[nth_error]in At;pose proof(IH key d At)as Rest.
   rewrite !SourcePredictionCounters.end_spec in *;cbn[firstn map]in *;unfold SourcePredictionAssembly.total in *;cbn[fold_right]in *;lia.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(parts bound:nat).
Hypothesis Parts:0<parts.
Lemma slot tables count ci:count<SourcePromiseFinePhase.below ds bound->
 SourcePromiseSlotBounds.Bounded bool bound(SourcePromiseCommitQueries.slotOk hash(SourcePromiseFinePhase.base ds hash parts)tables count ci).
Proof.
 intro Visible;unfold SourcePromiseCommitQueries.slotOk.
 destruct(SourceDeferredBase.baseGet hash(SourcePromiseFinePhase.base ds hash parts)(ci_name ci))as[[counter[index pos]]|]eqn:Hit;[|exact I].
 destruct(counter=?count)eqn:Equal;[|exact I];apply Nat.eqb_eq in Equal;subst counter.
 pose proof(SourcePredictionPast.at_record ds hash parts bound(ci_name ci)count index pos Parts Hit Visible)as Inside.
 apply andThen;split;[exact Inside|intro;exact I|exact Inside|intro;exact I].
Qed.
Lemma slots tables constants:forall count,count+length constants<=SourcePromiseFinePhase.below ds bound->
 SourcePromiseSlotBounds.Bounded bool bound(SourcePromiseCommitQueries.slotsOk hash(SourcePromiseFinePhase.base ds hash parts)tables count constants).
Proof.
 induction constants as[|ci rest IH];intros count Range;[exact I|].
 cbn[length]in Range;cbn[SourcePromiseCommitQueries.slotsOk];apply andThen;[apply slot;lia|apply IH;lia].
Qed.
Lemma commit tables constants count:count+length constants<=SourcePromiseFinePhase.below ds bound->
 SourcePromiseSlotBounds.Bounded bool bound(SourcePromiseCommitQueries.commitOk hash(SourcePromiseFinePhase.base ds hash parts)count constants tables).
Proof. intro Range;unfold SourcePromiseCommitQueries.commitOk;apply andThen;[apply slots;exact Range|exact I]. Qed.
End Program.
Theorem goodB ds hash parts key d result:0<parts->nth_error ds key=Some d->
 (forall constants tables group,result=inr(constants,tables,group)->length constants=length(SourceInstallSkel.predictSlots d))->
 SourcePromiseSlotBounds.Bounded bool(S key)(SourcePromiseFinePhase.goodB ds hash parts key result).
Proof.
 intros Parts At Width;unfold SourcePromiseFinePhase.goodB,SourcePromiseCommitQueries.goodB,SourcePublishedCommit.counters.
 assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside).
 destruct(SourcePins.SourcePins.andPinOk d);[destruct result as[error|[[constants tables]group]]|];try exact I.
 apply commit;[exact Parts|].
 unfold SourcePromiseFinePhase.below;rewrite(next_prefix ds key d At), (Width constants tables group eq_refl);lia.
Qed.
End SourcePromiseCommitReadBounds.
