(** The actual checker in the bare generated-recursion environment is
    sound before proving its new final runtime rules. Existing data/native
    services transport, while each new empty-rule entry has no iota run.
    This removes a potential circularity in checking generated RHSs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreKnot CoreReduction EnvironmentGrowth SourceModelExtension SourceScopes CoreLiterals
  SourceProjectionFrames SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant SourceTablePresence
  SourceActiveEta SourceActiveKnot SourceUnitCertificate NatEquationInvariant NatWfInvariant SourceRecursorEvidence
  BareRecursorEvidence BareRecursorCapabilities BareRecursorData SourceKnot.
Unset Implicit Arguments.
Module BareRecursorKnot.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CoreKnot.
Section Knot.
Context{V:Type}{ST:SetTheory V}{PP:@ProjectionPoint V ST}.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(p:InductiveBlocks.BlockShape)(g:ClassGen)
  (k:nat)(rcs:list InductiveBlocks.RecShape)(incoming gens:list ConstantVal)(classes:list nat)(ms:list TargetMajor).
Hypothesis accepted:classRecTysOk ops env g k rcs incoming classes=ret gens.
Local Abbreviation next:=(classFeR p ms gens classes env).
Variable modelR:EnvModel next.
Hypothesis growth:EnvironmentGrowth.Grows env(em_cval model)next(em_cval modelR).
Hypothesis nat_capability:natLit_wf env->CoreLiterals.natLitSupported env=true.
Hypothesis scoped:SourceScopes.Scoped env.
Hypothesis structural:NatEquationInvariant.Certified env(em_cval model).
Hypothesis wf:NatWfInvariant.Certified env(em_cval model).
Hypothesis table_presence:SourceTablePresence.Holds env.
Hypothesis projection_scope:SourceProjectionFrames.Scoped env.
Hypothesis projection_names:SourceProjectionInvariant.ConstructorNames env.
Hypothesis projection_types:SourceProjectionTypes.Holds env(em_cval model).
Hypothesis projection_fields:SourceProjectionFields.Holds env(em_cval model).
Hypothesis eta:SourceActiveEta.Values env(em_cval model).
Hypothesis units:SourceUnitCertificate.UnitTypes env(em_cval model).
Hypothesis recursors:SourceRecursorEvidence.Holds env(em_cval model).
Theorem sound:forall phi mode fuel,verifiedChecks mode=true->SourceKnot.Sound next modelR phi(pureKnot mode fuel).
Proof.
  intros phi mode fuel hv.
  destruct(BareRecursorCapabilities.generated ops env p g k rcs incoming classes gens ms accepted scoped)as[reserved scopedR].
  apply(@SourceActiveKnot.sound V ST PP next modelR phi).
  - exact scopedR.
  - apply(NatEquationInvariant.conservative env model next modelR growth);[intros c hc hs;exact(BareRecursorCapabilities.native p ms gens classes env c hs)|exact structural].
  - apply(NatWfInvariant.conservative env model next modelR growth);[intros c hc hs;exact(BareRecursorCapabilities.native p ms gens classes env c hs)|exact wf].
  - exact(BareRecursorCapabilities.nat_capability env next reserved nat_capability).
  - exact(BareRecursorData.scopes _ _ _ _ _ _ _ growth table_presence projection_scope).
  - exact(BareRecursorData.types _ _ _ _ _ _ _ growth table_presence projection_types).
  - exact(BareRecursorData.fields _ _ _ _ _ _ _ growth table_presence projection_names projection_fields).
  - exact(BareRecursorData.eta _ _ _ _ _ _ _ growth table_presence eta).
  - apply(SourceRecursorEvidence.reduction next modelR).
    exact(BareRecursorEvidence.classes _ _ _ _ _ _ _ (SourceModelExtension.grows _ _ _ _ growth)recursors).
  - exact(BareRecursorData.units _ _ _ _ _ _ _ growth units).
  - exact hv.
Qed.
End Knot.
End BareRecursorKnot.
Print Assumptions BareRecursorKnot.sound.
