(** Commit's done-record branch performs the actual reference get at
    each visited record, then uses the delivered packet. Reads and early
    exits occur in source order; the worker is never recomputed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins CachedInstallDriver
 SourceDiagnosticFailure SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit SourceParallelCommit SourceConstructedParallel SourceInstallReadArray.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticReferenceCommit.
Module P:=SourceDiagnosticInstallPacket.
Module O:=SourceDiagnosticParallelCommit.
Module D:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Module M:=SourceParallelCommit.
Module R:=SourceInstallReadArray.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet).
Variables(ds:list Declaration)(vis:list nat)(owner:nat).
Fixpoint loop(refs:list(R.Ref P.Packet))rest k i c fe pend:option(list(R.Ref P.Packet)*O.Outcome):=match rest with
 |[]=>Some(refs,O.Verdict(inr(D.mkAccumulator i fe pend)))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match R.peek P.Packet refs owner k with
     |Some(next,Some((k',r),good))=>if k'=?k then
       if good then match r with
         |inl error=>Some(next,O.Verdict(inl(F.CheckFailure error i)))
         |inr(L,Q,vg)=>loop next rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Some(next,O.Mispredicted k i M.PredictedSlot)
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d with
         |inl error=>Some(next,O.Verdict(inl error))|inr _=>Some(next,O.Mispredicted k i M.AndPin)end
       else Some(next,O.Mispredicted k i M.ResultIndex)
     |Some(next,None)=>Some(next,O.Mispredicted k i M.MissingResult)|None=>None end
     else Some(refs,O.Mispredicted k i M.PredictedCounter)
   |None=>Some(refs,O.Mispredicted k i M.PredictedCounter)end end.
Definition run refs:=loop refs ds 0 0 0(SourceIndex.make Env_empty)[].
Theorem loop_exact hash B slots:forall rest refs k i c fe pend,k+length rest<=length ds->
 R.Ready P.Packet(length ds)(P.computed mode fuel pins ds hash B slots vis)refs->exists next,
 loop refs rest k i c fe pend=Some(next,O.loop mode fuel pins ds hash B slots vis
   (SourceConstructedParallel.replies ds)rest k i c fe pend) /\
 R.Ready P.Packet(length ds)(P.computed mode fuel pins ds hash B slots vis)next.
Proof.
 induction rest as[|d rest IH];intros refs k i c fe pend Bound Ready.
 - exists refs;split;[reflexivity|exact Ready].
 - assert(Inside:k<length ds)by(cbn[length]in Bound;lia).
   cbn[loop O.loop];destruct(nth_error vis k)as[v|].
   + destruct(v=?c).
     * destruct(R.complete P.Packet(length ds)(P.computed mode fuel pins ds hash B slots vis)refs owner k Ready Inside)
       as[after[Read StillReady]].
       rewrite Read,(SourceConstructedParallel.replies_at ds k Inside).
       unfold P.computed,P.make;rewrite Nat.eqb_refl.
       destruct(SourceDiagnosticWorkerResult.goodB ds hash B slots vis k
         (SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash B slots vis k)).
       -- destruct(SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash B slots vis k)as[error|[[L Q]vg]].
          ++ exists after;split;[reflexivity|exact StillReady].
          ++ apply IH;[cbn[length]in Bound;lia|exact StillReady].
       -- exists after;split;[destruct(SourcePins.andPinOk d);[reflexivity|]
          ;destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d);reflexivity|exact StillReady].
     * exists refs;split;[reflexivity|exact Ready].
   + exists refs;split;[reflexivity|exact Ready].
Qed.
Theorem exact hash B slots refs:
 R.Ready P.Packet(length ds)(P.computed mode fuel pins ds hash B slots vis)refs->exists next,
 run refs=Some(next,O.run mode fuel pins ds hash B slots vis(SourceConstructedParallel.replies ds)) /\
 R.Ready P.Packet(length ds)(P.computed mode fuel pins ds hash B slots vis)next.
Proof. intro Ready;apply loop_exact;[lia|exact Ready]. Qed.
End Program.
End SourceDiagnosticReferenceCommit.
Print Assumptions SourceDiagnosticReferenceCommit.exact.
