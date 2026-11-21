(** The source commit value path executes its own installs from fresh
    slots and records, interleaving each actual peek/claim/publication
    with its ordered counter/packet checks. Every error stops in source
    order. A suspended acquisition has no finite result; it is not turned
    into a source diagnostic. Full worker scheduling remains separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins CachedInstallDriver
 SourceDiagnosticFailure SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit SourceParallelCommit SourceConstructedParallel
 SourceDiagnosticSelfInstallState SourceDiagnosticCommitAcquire SourceDiagnosticInstallPublication
 SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel SourcePredictionLookup SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCommit.
Module S:=SourceDiagnosticSelfInstallState.
Module A:=CachedInstallDriver.
Module O:=SourceDiagnosticParallelCommit.
Module F:=SourceDiagnosticFailure.
Module M:=SourceParallelCommit.
Module P:=SourceDiagnosticInstallPacket.
Module C:=SourceDiagnosticConstructedInstall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts owner:nat).
Definition vis:=SourcePublishedCommit.counters ds hash parts.
Fixpoint loop states refs rest k i c fe pend:option O.Outcome:=match rest with
 |[]=>Some(O.Verdict(inr(A.mkAccumulator i fe pend)))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match S.step mode fuel pins ds hash parts owner states refs k with
     |Some(next,stored,((k',r),good))=>if k'=?k then
       if good then match r with
         |inl error=>Some(O.Verdict(inl(F.CheckFailure error i)))
         |inr(L,Q,vg)=>loop next stored rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Some(O.Mispredicted k i M.PredictedSlot)
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(A.mkAccumulator i fe pend)d with
         |inl error=>Some(O.Verdict(inl error))|inr _=>Some(O.Mispredicted k i M.AndPin)end
       else Some(O.Mispredicted k i M.ResultIndex)
     |None=>None end
     else Some(O.Mispredicted k i M.PredictedCounter)
   |None=>Some(O.Mispredicted k i M.PredictedCounter)end end.
Definition run:=loop(fst(S.initial ds))(snd(S.initial ds))ds 0 0 0(SourceIndex.make Env_empty)[].
Theorem loop_exact:0<parts->forall rest states refs k i c fe pend,k+length rest<=length ds->
 S.Ready mode fuel pins ds hash parts k states refs->
 loop states refs rest k i c fe pend=Some(O.loop mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
  (C.slots mode fuel pins ds hash parts)vis(SourceConstructedParallel.replies ds)rest k i c fe pend).
Proof.
 intro Parts;induction rest as[|d rest IH];intros states refs k i c fe pend Bound Ready;[reflexivity|].
 assert(Inside:k<length ds)by(cbn[length]in Bound;lia).
 cbn[loop O.loop];destruct(nth_error vis k)as[v|];[|reflexivity];destruct(v=?c);[|reflexivity].
 destruct(S.complete mode fuel pins ds hash parts owner k states refs Parts Inside Ready)
 as[next[stored[Installed After]]].
 rewrite Installed,(SourceConstructedParallel.replies_at ds k Inside).
 unfold SourceDiagnosticInstallPublication.expected,P.computed,P.make;rewrite Nat.eqb_refl;fold vis.
 destruct(SourceDiagnosticWorkerResult.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
   (C.slots mode fuel pins ds hash parts)vis k
   (SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
    (C.slots mode fuel pins ds hash parts)vis k)).
 2:{destruct(SourcePins.andPinOk d);[reflexivity|].
    destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(A.mkAccumulator i fe pend)d);reflexivity. }
 destruct(SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
   (C.slots mode fuel pins ds hash parts)vis k)as[error|[[L Q]vg]];[reflexivity|].
 apply IH;[cbn[length]in Bound;lia|exact After].
Qed.
Theorem exact:0<parts->run=Some(C.run mode fuel pins ds hash parts).
Proof. intro Parts;apply(loop_exact Parts);[lia|apply S.initial_ready]. Qed.
Theorem serial:0<parts->run=Some(O.Verdict
 (SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds A.initial)).
Proof. intro Parts;rewrite(exact Parts),(SourceDiagnosticConstructedParallel.exact mode fuel pins ds hash parts Parts);reflexivity. Qed.
End Program.
End SourceDiagnosticSelfCommit.
Print Assumptions SourceDiagnosticSelfCommit.serial.
