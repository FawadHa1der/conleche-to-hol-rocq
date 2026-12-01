(** Actual heartbeat placement and all commit value branches reach the
    primitive foundation on acceptance. The packet vector and its shared
    provenance are derived from this execution, including report effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot CachedInstallDriver SourceIndex SourcePromiseFineCommitInitial SourcePromiseFineCommitState SourcePromiseReportedProgram
 SourcePromiseFineReportedInterpreter SourcePromiseFineReportedAccepted SourcePromiseFineReportedHistory SourcePromiseFineFullFoundation
 SourcePromiseFineFullCaller SourcePromiseFineSchedulerExecution SourcePublishedCommit SourceDiagnosticParallelCommit
 SourceDiagnosticInstallPacket SourceDiagnosticPacketCommit SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseFineReportedFoundation.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs total heartbeatTrace after calls installed jobs stride t0 choices checkTrace rep:
 0<parts->
 SourcePromiseFineReportedInterpreter.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs stride total t0
 (SourcePromiseReportedProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 (SourcePromiseFineCommitInitial.initial ds hash base gate installJobs stride)heartbeatTrace after calls
 (Normal(SourceDiagnosticParallelCommit.Verdict(inr installed)))->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)checkTrace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Commit Checked.
 destruct(SourcePromiseFineReportedAccepted.accepted mode CoreKnot.checkFuel pins ds hash parts base gate installJobs stride total t0
 (SourcePublishedCommit.counters ds hash parts)ds 0 0 0(SourceIndex.make Env_empty)[]
 (SourcePromiseFineCommitInitial.initial ds hash base gate installJobs stride)heartbeatTrace after calls installed Commit)
 as[packets[Size[Received Fold]]].
 destruct(SourcePromiseFineReportedHistory.history mode CoreKnot.checkFuel pins ds hash parts base gate installJobs stride total t0
 _ _ _ _ _ _ Commit)as[visits[Shared Receipts]].
 assert(Delivered:SourcePromiseFineFullCaller.Delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
  visits(map(@Some SourceDiagnosticInstallPacket.Packet)packets)).
 { intros key Inside;destruct(nth_error packets key)as[packet|]eqn:At.
   - exists packet;split;[rewrite nth_error_map,At;reflexivity|apply Receipts;exact(Received key packet At)].
   - apply nth_error_None in At;lia. }
 exact(SourcePromiseFineFullFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs visits(SourcePromiseFineCommitState.shared after)
 (map(@Some SourceDiagnosticInstallPacket.Packet)packets)installed jobs stride t0 choices checkTrace rep
 Parts Shared Delivered(Fold[]eq_refl)Checked).
Qed.
End Foundation.
End SourcePromiseFineReportedFoundation.
