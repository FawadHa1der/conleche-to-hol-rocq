(** Primitive foundation after acceptance of packets justified by one
    common caller/live execution. The primitive and metatheoretic assumptions
    stay explicit. This does not yet discharge enclosing source control,
    persistent marking, native refinement, or a successful run's existence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourceParallelCallerMachine SourceParallelCallerHistory SourceParallelCallerReceipt SourceParallelCallerCommit
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticParallelFoundation SourcePublishedCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelCallerFoundation.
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
 0<parts->SourceParallelCallerMachine.Trace T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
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
 rewrite(SourceParallelCallerCommit.exact T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs installStride programs visits after packets Parts Run Delivery)in Installed.
 exact(SourceDiagnosticParallelFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts _ _ _ installed jobs stride t0 choices trace rep Installed Checked).
Qed.
End Foundation.
End SourceParallelCallerFoundation.
