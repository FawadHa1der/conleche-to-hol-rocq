(** Primitive foundation after acceptance of actual retained-install
    receipts from the common dynamic runtime. The original primitive and
    metatheoretic hypotheses stay explicit and unchanged. Enclosing source
    task control must still establish delivery and the final checker call;
    marking, complete runtime initialization/cleanup and native refinement
    are separate open obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourceParallelCallerMachine SourceParallelCallerHistory SourceParallelRetainedReceipt SourceParallelRetainedCommit SourceParallelRuntimeMachine
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticParallelFoundation SourcePublishedCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRetainedFoundation.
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
 SourceParallelRetainedCommit.Delivered T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs visits packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Run Delivery Installed Checked.
 rewrite(SourceParallelRetainedCommit.exact T mode CoreKnot.checkFuel pins ds hash parts base gate installJobs installStride programs visits after packets Parts Run Delivery)in Installed.
 exact(SourceDiagnosticParallelFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts _ _ _ installed jobs stride t0 choices trace rep Installed Checked).
Qed.
End Foundation.
End SourceParallelRetainedFoundation.
Print Assumptions SourceParallelRetainedFoundation.accepted.
