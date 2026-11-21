(** Actual computed promise/reference value paths reach the constructed
    primitive foundation through the monitored checker. The primitive set
    laws, choice, tuple extensionality and tree metatheory stay explicit;
    this theorem does not claim native scheduler/memory refinement. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceCapableFoundation SourceDiagnosticConstructedFoundation SourceDiagnosticRuntimeChecks SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticRuntimeFoundation.
Local Opaque SourceDiagnosticRuntimeChecks.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts owner jobs stride t0 choices trace report env:0<parts->
 Runs(SourceDiagnosticRuntimeChecks.run mode pins ds hash parts owner jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Run;rewrite(SourceDiagnosticRuntimeChecks.exact mode pins ds hash parts owner jobs stride t0 choices Parts)in Run.
 exact(SourceDiagnosticConstructedFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
   ds hash parts jobs stride t0 choices trace report env Parts Run).
Qed.
End Foundation.
End SourceDiagnosticRuntimeFoundation.
Print Assumptions SourceDiagnosticRuntimeFoundation.accepted.
