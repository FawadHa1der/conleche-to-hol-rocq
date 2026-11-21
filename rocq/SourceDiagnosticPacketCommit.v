(** Ordered commit consumes actual delivered WRes fields. Under exact
    delivery it equals the previously checked worker-index presentation;
    no worker call is performed by this packet-consuming loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins CachedInstallDriver
 SourceDiagnosticFailure SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit SourceParallelCommit SourceConstructedParallel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPacketCommit.
Module P:=SourceDiagnosticInstallPacket.
Module O:=SourceDiagnosticParallelCommit.
Module D:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Module M:=SourceParallelCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet).
Variables(ds:list Declaration)(vis:list nat)(packets:list(option P.Packet)).
Fixpoint loop rest k i c fe pend:O.Outcome:=match rest with
 |[]=>O.Verdict(inr(D.mkAccumulator i fe pend))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match nth_error packets k with
     |Some(Some((k',r),good))=>if k'=?k then
       if good then match r with
         |inl error=>O.Verdict(inl(F.CheckFailure error i))
         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then O.Mispredicted k i M.PredictedSlot
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d with
         |inl error=>O.Verdict(inl error)|inr _=>O.Mispredicted k i M.AndPin end
       else O.Mispredicted k i M.ResultIndex
     |_=>O.Mispredicted k i M.MissingResult end
     else O.Mispredicted k i M.PredictedCounter
   |None=>O.Mispredicted k i M.PredictedCounter end end.
Definition run:=loop ds 0 0 0(SourceIndex.make Env_empty)[].
Theorem loop_exact hash B slots:
 (forall j,j<length ds->nth_error packets j=Some(Some(P.computed mode fuel pins ds hash B slots vis j)))->
 forall rest k i c fe pend,k+length rest<=length ds->
 loop rest k i c fe pend=O.loop mode fuel pins ds hash B slots vis(SourceConstructedParallel.replies ds)rest k i c fe pend.
Proof.
 intro Delivered;induction rest as[|d rest IH];intros k i c fe pend Bound;[reflexivity|].
 assert(Inside:k<length ds)by(cbn[length]in Bound;lia).
 cbn[loop O.loop];destruct(nth_error vis k)as[v|];[|reflexivity].
 destruct(v=?c);[|reflexivity].
 rewrite(Delivered k Inside),(SourceConstructedParallel.replies_at ds k Inside).
 unfold P.computed,P.make;rewrite Nat.eqb_refl.
 destruct(SourceDiagnosticWorkerResult.goodB ds hash B slots vis k
   (SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash B slots vis k));[|reflexivity].
 destruct(SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash B slots vis k)as[error|[[L Q]vg]];[reflexivity|].
 apply IH;cbn[length]in Bound;lia.
Qed.
Theorem exact hash B slots:
 (forall j,j<length ds->nth_error packets j=Some(Some(P.computed mode fuel pins ds hash B slots vis j)))->
 run=O.run mode fuel pins ds hash B slots vis(SourceConstructedParallel.replies ds).
Proof. intro Delivered;apply loop_exact;[exact Delivered|lia]. Qed.
End Program.
End SourceDiagnosticPacketCommit.
Print Assumptions SourceDiagnosticPacketCommit.exact.
