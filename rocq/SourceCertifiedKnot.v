(** The actual recursive checker with structural native arithmetic supplied
    by its persistent accepted-certificate invariant. Remaining capabilities
    are stated explicitly, including the separate WF operation pins. *)
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall MajorPreparation CoreLiterals CoreNative CoreReduction CoreInference
  CoreCertificates CoreKnot PropRead SourceClaims SourceKnot SourceCertificates SourceFastPoint
  SourceScopes NatOperationChecks NatEquationInvariant SourceCertifiedNat.
Unset Implicit Arguments.
Module SourceCertifiedKnot.
Import BlockInstallation CoreReduction CoreKnot.
Section Knot.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let Sound := SourceKnot.Sound env m phi.
Hypothesis scoped : SourceScopes.Scoped env.
Hypothesis structural_nat : NatEquationInvariant.Certified env (em_cval m).
Hypothesis nat_capability : natLit_wf env -> CoreLiterals.natLitSupported env=true.
Hypothesis projection_full : forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T -> SourceClaims.Full env m phi d e te ->
  SourceClaims.Red env m phi d te te' -> SourceClaims.Full env m phi d (EProj sn i e) T.
Hypothesis projection_io : forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T -> SourceClaims.IO env m phi d e te ->
  SourceClaims.Red env m phi d te te' -> SourceClaims.IO env m phi d (EProj sn i e) T.
Hypothesis wf_pins : forall c, Name_mem c CoreNative.natOpWfNames=true -> CoreNative.natOpStored env c=true ->
  NatOperationChecks.natOpGuard env c=true /\ NatOperationChecks.natOpStoredOk env c=true.
Hypothesis wf_values : forall c, Name_mem c CoreNative.natOpWfNames=true -> CoreNative.natOpStored env c=true ->
  forall a b out, CoreNative.natOpResult c a b=Some out -> forall rho,
    WellDenoted (em_cval m) env phi rho out /\
    interp (em_cval m) env phi rho (EApp (EApp (EConst c nil) (ELit (LitNat a))) (ELit (LitNat b))) =
    interp (em_cval m) env phi rho out.
Hypothesis iota_steps : forall mode r, verifiedChecks mode=true -> Sound r -> forall d e e',
  MajorPreparation.runIota mode (majorCalls r) env d e=ret (Some e') -> SourceClaims.Red env m phi d e e'.
Hypothesis projection_steps : forall mode r, verifiedChecks mode=true -> Sound r -> forall d sn i e e',
  reduceProjCore mode r env d sn i e=ret (Some e') -> SourceClaims.Red env m phi d (EProj sn i e) e'.
Hypothesis struct_eta : forall r, Sound r -> forall d a b,
  CoreCertificates.structEtaCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis struct_unit : forall r, Sound r -> forall d a b,
  CoreCertificates.structUnitCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Theorem sound : forall fuel mode, verifiedChecks mode=true -> Sound (pureKnot mode fuel).
Proof.
  intros fuel mode hv; apply SourceKnot.sound; try assumption.
  - exact (SourceScopes.declaration_scope env scoped).
  - exact (SourceScopes.definition_scope env scoped).
  - exact (SourceCertifiedNat.pins env m phi structural_nat wf_pins).
  - exact (SourceCertifiedNat.values env m phi structural_nat wf_values).
  - exact (SourceFastPoint.positive env m phi (SourceScopes.declaration_scope env scoped) (SourceScopes.definition_scope env scoped)).
Qed.
End Knot.
End SourceCertifiedKnot.
Print Assumptions SourceCertifiedKnot.sound.
