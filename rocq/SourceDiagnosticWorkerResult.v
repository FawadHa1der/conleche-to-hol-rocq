(** Actual parallel-install workerRes, slot publication and goodB, with
    full source errors. The missing-record case has its literal source
    internal diagnostic; its erased site is proof-side metadata only. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceWorkerView SourcePins SourceDeferredSlots SourceWorkerResult
 SourceDiagnosticResult SourceDiagnosticRecordInstall ScanTypes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticWorkerResult.
Module R:=SourceDiagnosticResult.
Module I:=SourceDiagnosticRecordInstall.
Module W:=SourceWorkerResult.
Definition missing:=R.mkError(BlockInstallation.mkBlockError BlockInstallation.Internal BlockInstallation.NoFormer)
 (ScanTypes.bytes("parallel install: no such record"%string)).
Definition workerRes mode fuel pins ds hash B slots vis k:=match nth_error ds k,nth_error vis k with
 |Some d,Some v=>I.installStep mode fuel pins(SourceWorkerView.make hash B slots v)d
 |_,_=>inl missing end.
Definition slotOfRes(r:R.Result SourceRecordInstall.SourceRecordInstall.Output):=match r with
 |inl _=>([],[])|inr(L,Q,_) =>(L,Q)end.
Definition goodB ds hash B slots vis k(r:R.Result SourceRecordInstall.SourceRecordInstall.Output):=
 match nth_error ds k,nth_error vis k with
 |Some d,Some v=>SourcePins.andPinOk d&&match r with
   |inl _=>true|inr(L,Q,_)=>SourceDeferredSlots.commitOk hash B slots v L Q end
 |_,_=>false end.
Theorem erase mode fuel pins ds hash B slots vis k:R.erase(workerRes mode fuel pins ds hash B slots vis k)=
 W.workerRes mode fuel pins(R.tag missing)ds hash B slots vis k.
Proof.
 unfold workerRes,W.workerRes;destruct(nth_error ds k), (nth_error vis k);try reflexivity;apply I.erase.
Qed.
Theorem slot_erase r:slotOfRes r=W.slotOfRes(R.erase r).
Proof. destruct r as[error|[[L Q]vg]];reflexivity. Qed.
Theorem good_erase ds hash B slots vis k r:goodB ds hash B slots vis k r=W.goodB ds hash B slots vis k(R.erase r).
Proof. unfold goodB,W.goodB;destruct(nth_error ds k),(nth_error vis k),r as[error|[[L Q]vg]];reflexivity. Qed.
Theorem good_spec ds hash B slots vis k r:goodB ds hash B slots vis k r=true->
 forall d v,nth_error ds k=Some d->nth_error vis k=Some v->SourcePins.andPinOk d=true /\
 forall L Q vg,r=inr(L,Q,vg)->SourceDeferredSlots.commitOk hash B slots v L Q=true.
Proof.
 intros Good d v Record Counter;unfold goodB in Good;rewrite Record,Counter in Good.
 apply andb_true_iff in Good as[Pin Slots];split;[exact Pin|].
 intros L Q vg Equal;rewrite Equal in Slots;exact Slots.
Qed.
Theorem at_record mode fuel pins ds hash B slots vis k d v:nth_error ds k=Some d->nth_error vis k=Some v->
 workerRes mode fuel pins ds hash B slots vis k=I.installStep mode fuel pins(SourceWorkerView.make hash B slots v)d.
Proof. intros Record Counter;unfold workerRes;rewrite Record,Counter;reflexivity. Qed.
Theorem missing_source:R.source missing=SourceCheckError.SourceCheckError.Internal(ScanTypes.bytes("parallel install: no such record"%string)).
Proof. reflexivity. Qed.
Record Packet mode fuel pins ds hash B slots vis:=mkPacket{
 position:nat;result:R.Result SourceRecordInstall.SourceRecordInstall.Output;good:bool;
 computed:result=workerRes mode fuel pins ds hash B slots vis position;
 checked:good=true->forall d v,nth_error ds position=Some d->nth_error vis position=Some v->
   SourcePins.andPinOk d=true /\ forall L Q vg,result=inr(L,Q,vg)->SourceDeferredSlots.commitOk hash B slots v L Q=true}.
Definition execute mode fuel pins ds hash B slots vis k:Packet mode fuel pins ds hash B slots vis:=
 mkPacket mode fuel pins ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k)
   (goodB ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k))eq_refl
   (good_spec ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k)).
End SourceDiagnosticWorkerResult.
Print Assumptions SourceDiagnosticWorkerResult.erase.
Print Assumptions SourceDiagnosticWorkerResult.good_spec.
Print Assumptions SourceDiagnosticWorkerResult.execute.
