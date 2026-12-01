(** Full commit-loop value control with the heartbeat in its literal
    position, before the prediction guard and before acquisition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourcePromiseCommitProgram SourceIndex SourceIndexDelta SourceRecordInstall SourcePins
 CachedInstallDriver SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticPacketCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseReportedProgram.
Module V:=SourcePromiseCommitProgram.
Inductive Program:=Return(result:V.O.Outcome)|Acquire(key:nat)(next:option V.P.Packet->Program)
 |Report(position:nat)(declaration:Declaration)(next:Program).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(vis:list nat).
Fixpoint loop rest k i c fe pend:Program:=match rest with
 |[]=>Return(V.O.Verdict(inr(V.D.mkAccumulator i fe pend)))
 |d::rest=>Report i d(match nth_error vis k with
   |Some v=>if v=?c then Acquire k(fun answer=>match answer with
     |Some((k',r),good)=>if k'=?k then
       if good then match r with
         |inl error=>Return(V.O.Verdict(inl(V.F.CheckFailure error i)))
         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Return(V.O.Mispredicted k i V.M.PredictedSlot)
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(V.D.mkAccumulator i fe pend)d with
         |inl error=>Return(V.O.Verdict(inl error))|inr _=>Return(V.O.Mispredicted k i V.M.AndPin)end
       else Return(V.O.Mispredicted k i V.M.ResultIndex)
     |None=>Return(V.O.Mispredicted k i V.M.MissingResult)end)
     else Return(V.O.Mispredicted k i V.M.PredictedCounter)
   |None=>Return(V.O.Mispredicted k i V.M.PredictedCounter)end)end.
Definition run ds:=loop ds 0 0 0(SourceIndex.make Env_empty)[].
End Program.
Fixpoint evaluate packets(program:Program):V.O.Outcome:=match program with
 |Return result=>result|Report _ _ next=>evaluate packets next
 |Acquire key next=>evaluate packets(next(match nth_error packets key with Some answer=>answer|None=>None end))end.
Theorem exact mode fuel pins vis packets rest:forall k i c fe pend,
 evaluate packets(loop mode fuel pins vis rest k i c fe pend)=
 SourceDiagnosticPacketCommit.loop mode fuel pins vis packets rest k i c fe pend.
Proof.
 induction rest as[|d rest IH];intros k i c fe pend;[reflexivity|].
 cbn[loop SourceDiagnosticPacketCommit.loop evaluate];destruct(nth_error vis k)as[v|];[|reflexivity].
 destruct(v=?c);[|reflexivity];cbn[evaluate].
 destruct(nth_error packets k)as[[[[key result]good]|]|];try reflexivity.
 destruct(key=?k);[|reflexivity];destruct good.
 - destruct result as[error|[[constants tables]group]];[reflexivity|apply IH].
 - destruct(SourcePins.andPinOk d);[reflexivity|].
   destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)
    (CachedInstallDriver.mkAccumulator i fe pend)d);reflexivity.
Qed.
End SourcePromiseReportedProgram.
