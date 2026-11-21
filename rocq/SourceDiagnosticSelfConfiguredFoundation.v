(** Source-computed job configuration and chunk-initialized self-install
    checking reach the primitive foundation. Primitive set laws and the
    metatheory remain explicit; native/runtime boundaries are separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceCapableFoundation SourceDiagnosticSelfFoundation SourceDiagnosticSelfConfigured SourceInstallChunkInitialization SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSelfConfiguredFoundation.
Local Opaque SourceDiagnosticSelfConfigured.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash jobs stride t0 choices trace report env:
 Runs(SourceDiagnosticSelfConfigured.run mode pins ds hash jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intro Run;rewrite SourceDiagnosticSelfConfigured.exact in Run.
 exact(SourceDiagnosticSelfFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
   ds hash(SourceInstallChunkInitialization.parts jobs)(SourceDiagnosticSelfConfigured.owner jobs stride)
   jobs stride t0 choices trace report env(SourceInstallChunkInitialization.parts_positive jobs)Run).
Qed.
End Foundation.
End SourceDiagnosticSelfConfiguredFoundation.
Print Assumptions SourceDiagnosticSelfConfiguredFoundation.accepted.
