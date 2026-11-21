(** Source-configured commit, actual error cleanup and monitored checking reach the explicit primitive foundation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceCapableFoundation SourceDiagnosticFoundation SourceDiagnosticSelfCleanChecks SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCleanFoundation.
Local Opaque SourceDiagnosticSelfCleanChecks.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash jobs stride t0 choices trace report env:
 Runs(SourceDiagnosticSelfCleanChecks.run mode pins ds hash jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intro Run;pose proof(SourceDiagnosticSelfCleanChecks.accepted mode pins ds hash jobs stride t0 choices trace report env Run)as Checked.
 split.
 - exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta ds env Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta ds env ci Checked).
Qed.
End Foundation.
End SourceDiagnosticSelfCleanFoundation.
Print Assumptions SourceDiagnosticSelfCleanFoundation.accepted.
