(** The literal accepting commit path: each counter guard, delivered
    index and good/result branch is taken in order. The actual acquisition
    threads its shared state, live state, self statistics and counters.
    Rejection, reporting and final worker cleanup require their own paths. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCommitState SourceIndex SourceIndexDelta SourceRecordInstall
 CachedInstallDriver SourceDiagnosticInstallPacket.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseAcceptedCommit.
Module C:=SourcePromiseCommitState.
Module P:=SourceDiagnosticInstallPacket.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Inductive Run:list Declaration->nat->nat->nat->SourceIndex.Indexed->list CachedPending.CachedPending.Pending->
 C.State->C.State->list P.Packet->CachedInstallDriver.Accumulator->Prop:=
 |done:forall k i c fe pend s,Run[]k i c fe pend s s[](CachedInstallDriver.mkAccumulator i fe pend)
 |more:forall d rest k i c fe pend before visits mid after constants tables group packets installed,
 nth_error vis k=Some c->
 C.Acquire mode fuel pins ds hash parts base gate jobs k before visits mid(P.make k(inr(constants,tables,group))true)->
 Run rest(S k)(S i)(c+length constants)(SourceIndexDelta.pushDelta constants tables fe)
 (SourceRecordInstall.pushPending pend i c group)mid after packets installed->
 Run(d::rest)k i c fe pend before after(P.make k(inr(constants,tables,group))true::packets)installed.
End Program.
End SourcePromiseAcceptedCommit.
