(** Actual ordered successful acquisitions construct exactly the packet
    vector consumed by the source commit fold. No vector is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseAcceptedCommit SourcePromiseCommitState SourceDiagnosticPacketCommit
 SourceDiagnosticParallelCommit SourceDiagnosticInstallPacket SourceIndex CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseAcceptedFold.
Module A:=SourcePromiseAcceptedCommit.
Module P:=SourceDiagnosticInstallPacket.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Theorem size rest k i c fe pend before after packets installed:
 A.Run mode fuel pins ds hash parts base gate jobs vis rest k i c fe pend before after packets installed->
 length packets=length rest.
Proof. intro Run;induction Run;cbn[length];[reflexivity|rewrite IHRun;reflexivity]. Qed.
Theorem fold rest k i c fe pend before after packets installed:
 A.Run mode fuel pins ds hash parts base gate jobs vis rest k i c fe pend before after packets installed->
 forall front,length front=k->
 SourceDiagnosticPacketCommit.loop mode fuel pins vis(front++map(@Some P.Packet)packets)rest k i c fe pend=
 SourceDiagnosticParallelCommit.Verdict(inr installed).
Proof.
 intro Run;induction Run as[k i c fe pend s|d rest k i c fe pend before visits mid after constants tables group packets installed Counter Acquire Tail IH];intros front Length.
 - reflexivity.
 - cbn[map SourceDiagnosticPacketCommit.loop];rewrite Counter,Nat.eqb_refl.
   rewrite nth_error_app2 by lia;rewrite Length,Nat.sub_diag;cbn[nth_error P.make].
   rewrite Nat.eqb_refl.
   pose proof(IH(front++[Some(P.make k(inr(constants,tables,group))true)])
    ltac:(rewrite app_length,Length;cbn[length];lia))as Next.
   rewrite<-app_assoc in Next;cbn[app]in Next;exact Next.
Qed.
Theorem run before after packets installed:
 A.Run mode fuel pins ds hash parts base gate jobs vis ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed->
 SourceDiagnosticPacketCommit.run mode fuel pins ds vis(map(@Some P.Packet)packets)=
 SourceDiagnosticParallelCommit.Verdict(inr installed).
Proof.
 intro Run;exact(fold ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed Run[]eq_refl).
Qed.
End Program.
End SourcePromiseAcceptedFold.
