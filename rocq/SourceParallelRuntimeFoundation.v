(** The explicit primitive foundation is preserved by the dynamic runtime.
    Packet provenance is projected from the same caller execution while live
    call boundaries and private reference effects proceed in that runtime.
    The full source task PCs must still produce delivery and place the final
    monitored check; marking/native effects and termination remain separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourceParallelCallerMachine SourceParallelCallerHistory SourceParallelCallerReceipt SourceParallelCallerCommit
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticParallelFoundation SourcePublishedCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects SourceParallelRuntimeMachine SourceParallelRuntimeProjection SourceParallelCallerFoundation.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeFoundation.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted T ds hash parts base gate installJobs installStride programs visits after packets installed jobs stride t0 choices trace rep:
 0<parts->SourceParallelRuntimeMachine.Trace T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourceParallelCallerMachine.initial T ds hash base gate installJobs installStride programs)visits after->
 SourceParallelCallerReceipt.Delivered T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs visits packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Run Delivery Installed Checked.
 set(anchor:=SourceParallelCallerMachine.initial T ds hash base gate installJobs installStride programs).
 destruct(SourceParallelRuntimeProjection.history T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs anchor _ _ _ Run)as[projected[Actual Members]].
 change(SourceParallelCallerMachine.Trace T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourceParallelCallerMachine.scheduled T anchor(SourceParallelCallerMachine.caller T anchor))projected
 (SourceParallelRuntimeProjection.retained T anchor after))in Actual.
 rewrite SourceParallelCallerMachine.same in Actual.
 exact(SourceParallelCallerFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 T ds hash parts base gate installJobs installStride programs projected(SourceParallelRuntimeProjection.retained T anchor after)
 packets installed jobs stride t0 choices trace rep Parts Actual
 (SourceParallelRuntimeProjection.delivered T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs anchor visits projected packets Members Delivery)Installed Checked).
Qed.
End Foundation.
End SourceParallelRuntimeFoundation.
