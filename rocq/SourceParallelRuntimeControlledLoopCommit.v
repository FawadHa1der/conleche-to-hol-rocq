(** Successful literal ordered commit is the diagnostic source commit.
    Both the consumed packet vector and every packet's common final meaning
    are derived from its report/acquisition execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledLoopAccepted
 SourceParallelRuntimeControlledLoopHistory SourcePromiseReportedProgram SourceParallelRuntimeMachine
 SourceParallelCallerMachine SourceParallelRuntimeMixedLive SourceParallelCallerHistory SourcePromiseFineHistory
 SourceDiagnosticInstallPacket SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourceDiagnosticPromiseView SourcePredictionLookup SourcePublishedCommit SourceConstructedParallel SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledLoopCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Theorem exact installStride programs prefix before trace after calls installed:
 0<parts->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 (SourcePromiseReportedProgram.run mode fuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 before trace after calls(Normal(SourceDiagnosticParallelCommit.Verdict(inr installed)))->
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value after))
 (SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds)=SourceDiagnosticParallelCommit.Verdict(inr installed).
Proof.
 intros Parts Prefix Run.
 destruct(SourceParallelRuntimeControlledLoopAccepted.accepted mode fuel pins ds hash parts base gate jobs owner stride total t0
  (SourcePublishedCommit.counters ds hash parts)ds 0 0 0(SourceIndex.SourceIndex.make Env_empty)[]before trace after calls installed Run)
 as[packets[Size[Received Fold]]].
 assert(Delivered:forall key,key<length ds->nth_error(map(@Some SourceDiagnosticInstallPacket.Packet)packets)key=
  Some(Some(SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
   (SourceDiagnosticPromiseView.snapshot(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value after))
   (SourcePublishedCommit.counters ds hash parts)key))).
 { intros key Bound;assert(Inside:key<length packets)by lia.
   destruct(nth_error packets key)as[packet|]eqn:At.
   - rewrite nth_error_map,At;cbn[option_map].
     assert(Member:In(key,Some packet)calls).
     { exact(Received key packet At). }
     pose proof(SourceParallelRuntimeControlledLoopHistory.received mode fuel pins ds hash parts base gate jobs owner stride total t0
      _ _ _ _ _ _ Run installStride programs prefix[after]after key packet Parts Bound Prefix
      (SourceParallelRuntimeMachine.done SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs after)Member)as Exact.
     unfold SourcePromiseFineHistory.expected in Exact;rewrite Exact;reflexivity.
   - apply nth_error_None in At;lia. }
 specialize(Fold[]eq_refl);cbn[app]in Fold.
 change(SourceDiagnosticPacketCommit.run mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)
  (map(@Some SourceDiagnosticInstallPacket.Packet)packets)=SourceDiagnosticParallelCommit.Verdict(inr installed))in Fold.
 rewrite(SourceDiagnosticPacketCommit.exact mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)
  (map(@Some SourceDiagnosticInstallPacket.Packet)packets)hash(SourcePredictionLookup.actual ds hash parts)
  (SourceDiagnosticPromiseView.snapshot(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value after))Delivered)in Fold.
 exact Fold.
Qed.
End Program.
End SourceParallelRuntimeControlledLoopCommit.
Print Assumptions SourceParallelRuntimeControlledLoopCommit.exact.
