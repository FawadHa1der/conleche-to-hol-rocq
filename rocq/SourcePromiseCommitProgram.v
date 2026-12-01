(** Literal value-control program for every commitLoop branch. Acquisition
    is the only instruction: its interpreter executes peek/claim/install/
    wait. The program itself computes all guards and all rejection values.
    Heartbeat IO and the outer cleanup handlers are not included here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins
 CachedInstallDriver SourceDiagnosticFailure SourceDiagnosticInstallFold SourceDiagnosticComplete
 SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit SourceParallelCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCommitProgram.
Module P:=SourceDiagnosticInstallPacket.
Module O:=SourceDiagnosticParallelCommit.
Module D:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Module M:=SourceParallelCommit.
Inductive Program:=Return(result:O.Outcome)|Acquire(key:nat)(next:option P.Packet->Program).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(vis:list nat).
Fixpoint loop rest k i c fe pend:Program:=match rest with
 |[]=>Return(O.Verdict(inr(D.mkAccumulator i fe pend)))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then Acquire k(fun answer=>match answer with
     |Some((k',r),good)=>if k'=?k then
       if good then match r with
         |inl error=>Return(O.Verdict(inl(F.CheckFailure error i)))
         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Return(O.Mispredicted k i M.PredictedSlot)
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d with
         |inl error=>Return(O.Verdict(inl error))|inr _=>Return(O.Mispredicted k i M.AndPin)end
       else Return(O.Mispredicted k i M.ResultIndex)
     |None=>Return(O.Mispredicted k i M.MissingResult)end)
     else Return(O.Mispredicted k i M.PredictedCounter)
   |None=>Return(O.Mispredicted k i M.PredictedCounter)end end.
Definition run ds:=loop ds 0 0 0(SourceIndex.make Env_empty)[].
End Program.
End SourcePromiseCommitProgram.
