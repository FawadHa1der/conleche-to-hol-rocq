(** Exact value-level workerRes, slotOfRes and goodB from Driver/ParInstall.
    The out-of-range diagnostic payload is a parameter; all reached
    record theorems derive the valid lookup and do not use that payload. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceDeferredBase SourceDeferredSlots
 SourceWorkerView SourcePins SourceRecordInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceWorkerResult.
Import BlockInstallation SourceRecordInstall.
Definition workerRes mode fuel pins missing ds hash B slots vis k:Result Output:=
 match nth_error ds k,nth_error vis k with
 |Some d,Some v=>installStep mode fuel pins(SourceWorkerView.make hash B slots v)d
 |_,_=>inl missing end.
Definition slotOfRes(r:Result Output):=match r with|inl _=>([],[])|inr(L,Q,_) =>(L,Q)end.
Definition goodB ds hash B slots vis k(r:Result Output):=
 match nth_error ds k,nth_error vis k with
 |Some d,Some v=>SourcePins.andPinOk d && match r with
   |inl _=>true|inr(L,Q,_)=>SourceDeferredSlots.commitOk hash B slots v L Q end
 |_,_=>false end.
Definition GoodAt ds hash B slots vis k(r:Result Output):=forall d v,
 nth_error ds k=Some d->nth_error vis k=Some v->SourcePins.andPinOk d=true /\
 forall L Q vg,r=ret(L,Q,vg)->SourceDeferredSlots.commitOk hash B slots v L Q=true.
Theorem good_spec ds hash B slots vis k r:goodB ds hash B slots vis k r=true->GoodAt ds hash B slots vis k r.
Proof.
 intros Good d v Record Counter;unfold goodB in Good;rewrite Record,Counter in Good.
 apply andb_true_iff in Good as[Pin Slots];split;[exact Pin|].
 intros L Q vg Equal;rewrite Equal in Slots;exact Slots.
Qed.
Theorem at_record mode fuel pins missing ds hash B slots vis k d v:
 nth_error ds k=Some d->nth_error vis k=Some v->
 workerRes mode fuel pins missing ds hash B slots vis k=
 installStep mode fuel pins(SourceWorkerView.make hash B slots v)d.
Proof. intros Record Counter;unfold workerRes;rewrite Record,Counter;reflexivity. Qed.
Record Packet mode fuel pins missing ds hash B slots vis:=mkPacket{
 position:nat;result:Result Output;good:bool;
 computed:result=workerRes mode fuel pins missing ds hash B slots vis position;
 checked:good=true->GoodAt ds hash B slots vis position result}.
Definition execute mode fuel pins missing ds hash B slots vis k:
 Packet mode fuel pins missing ds hash B slots vis:=
 mkPacket mode fuel pins missing ds hash B slots vis k
 (workerRes mode fuel pins missing ds hash B slots vis k)
 (goodB ds hash B slots vis k(workerRes mode fuel pins missing ds hash B slots vis k))
 eq_refl (good_spec ds hash B slots vis k(workerRes mode fuel pins missing ds hash B slots vis k)).
Theorem executed mode fuel pins missing ds hash B slots vis k:
 result _ _ _ _ _ _ _ _ _(execute mode fuel pins missing ds hash B slots vis k)=
 workerRes mode fuel pins missing ds hash B slots vis k /\
 good _ _ _ _ _ _ _ _ _(execute mode fuel pins missing ds hash B slots vis k)=
 goodB ds hash B slots vis k(workerRes mode fuel pins missing ds hash B slots vis k).
Proof. split;reflexivity. Qed.
End SourceWorkerResult.
Print Assumptions SourceWorkerResult.good_spec.
Print Assumptions SourceWorkerResult.executed.
