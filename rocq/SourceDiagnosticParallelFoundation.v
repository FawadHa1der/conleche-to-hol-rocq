(** Actual rich parallel commit and monitored checking reach the same
    constructed primitive foundation. Publication/delivery observations
    and typed IO replies are explicit, as are primitive laws/metatheory. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePredictionLookup SourceDiagnosticParallelCommit SourceDiagnosticParallelChecks
 SourcePoolMonitoredResults SourceCapableFoundation SourceDiagnosticFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticParallelFoundation.
Module A:=CachedInstallDriver.
Module D:=SourceDiagnosticParallelCommit.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts slots vis replies installed jobs stride t0 choices trace rep:
 D.run mode CoreKnot.checkFuel pins ds hash(SourcePredictionLookup.actual ds hash parts)slots vis replies=D.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(A.environment installed)(A.pendingChecks installed)
   jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(A.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Installed Run;pose proof(SourceDiagnosticParallelChecks.accepted mode pins ds hash parts slots vis replies installed
   jobs stride t0 choices trace rep Installed Run)as Checked.
 split.
 - exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta ds _ Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta ds _ ci Checked).
Qed.
End Foundation.
End SourceDiagnosticParallelFoundation.
Print Assumptions SourceDiagnosticParallelFoundation.accepted.
