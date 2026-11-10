(** The actual mutual checker knot with eta reconstruction required only
    at enabled source projection slots. The inference, reduction and
    equality conclusions are unchanged; all other installed services retain
    their exact static contracts. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall MajorPreparation CoreLiterals CoreNative CoreReduction CoreInference
  CoreCertificates CoreDefEq CoreKnot CoreRigid PropRead SourceClaims SourceConstants
  SourceWhnf SourceCompare SourceInfer SourceInferIO SourceOffset SourcePropExecution
  SourceCertificates SourceDeclaration SourceNative NatOperationChecks NatOperationTyping
  SourceKnot SourceFastPoint SourceScopes SourceUnitCertificate SourceCertifiedNat NatEquationInvariant NatWfInvariant NatWfGround SourceProjectionFrames SourceProjectionTypes SourceProjectionFields
  SourceProjectionTyping SourceProjectionReduction SourceProjectionInferIO SourceEtaValues SourceStructureEta SourceActiveEta.
Unset Implicit Arguments.
Module SourceActiveKnot.
Import BlockInstallation CoreReduction CoreKnot.
Local Opaque whnfLoopFuel whnfCoreLoopFuel CoreDefEq.defeqLoopFuel checkFuel.
Section Knot.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Local Abbreviation Sound := (SourceKnot.Sound env m phi).
Local Abbreviation core_sound := (SourceKnot.core_sound env m phi).
Local Abbreviation whnf_sound := (SourceKnot.whnf_sound env m phi).
Local Abbreviation infer_sound := (SourceKnot.infer_sound env m phi).
Local Abbreviation defeq_sound := (SourceKnot.defeq_sound env m phi).
Local Abbreviation eager_sound := (SourceKnot.eager_sound env m phi).
Local Abbreviation io_sound := (SourceKnot.io_sound env m phi).
Hypothesis scoped:SourceScopes.Scoped env.
Local Definition declaration_scope:=SourceScopes.declaration_scope env scoped.
Local Definition definition_scope:=SourceScopes.definition_scope env scoped.
Hypothesis structural_nat:NatEquationInvariant.Certified env(em_cval m).
Hypothesis wf_nat:NatWfInvariant.Certified env(em_cval m).
Hypothesis nat_capability : natLit_wf env -> CoreLiterals.natLitSupported env=true.
Hypothesis projection_scope:SourceProjectionFrames.Scoped env.
Hypothesis projection_types:SourceProjectionTypes.Holds env(em_cval m).
Hypothesis projection_fields:SourceProjectionFields.Holds env(em_cval m).
Hypothesis eta_values:SourceActiveEta.Values env(em_cval m).
Local Definition projection_full:=SourceProjectionTyping.full env m phi projection_scope projection_types.
Local Definition native_pins:=SourceCertifiedNat.pins env m phi structural_nat(NatWfInvariant.pins env(em_cval m)wf_nat phi).
Local Definition native_values:=SourceCertifiedNat.values env m phi structural_nat(NatWfGround.values env m phi structural_nat wf_nat).
Local Abbreviation native_steps := (SourceKnot.native_steps env m phi native_pins native_values).
Hypothesis iota_steps : forall fuel mode, verifiedChecks mode=true ->
  (forall k mode', k<=fuel -> verifiedChecks mode'=true -> Sound(pureKnot mode' k)) -> forall d e e',
  MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some e') ->
  SourceClaims.Red env m phi d e e'.
Lemma projection_steps:forall mode r,Sound r->forall d sn i e e',
  reduceProjCore mode r env d sn i e=ret(Some e')->SourceClaims.Red env m phi d(EProj sn i e)e'.
Proof. intros mode r hs;exact(SourceProjectionReduction.reduction env m phi projection_fields mode r(whnf_sound r hs)). Qed.
Local Definition fast_point := SourceFastPoint.positive env m phi declaration_scope definition_scope.
Hypothesis unit_types:SourceUnitCertificate.UnitTypes env(em_cval m).
Lemma comparison_body:forall mode r,verifiedChecks mode=true->Sound r->
  (forall d a b,CoreCertificates.proofIrrel r env d a b=ret true->SourceClaims.DefEq env m phi d a b)->
  (forall d a b,CoreCertificates.structUnitCert r env d a b=ret true->SourceClaims.DefEq env m phi d a b)->
  (forall d a b,CoreCertificates.structEtaCert r env d a b=ret true->SourceClaims.DefEq env m phi d a b)->
  forall d a b,CoreDefEq.defeqBody mode r env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Proof.
  intros mode r hv hs hf hu he d a b h.
  eapply SourceCompare.body;[exact hv|exact definition_scope|exact(defeq_sound r hs)|
    exact(infer_sound r hs)|exact(io_sound r hs)|exact(core_sound r hs)|exact(whnf_sound r hs)| | | | | |exact h].
  - exact(SourceOffset.comparison env m phi nat_capability r(defeq_sound r hs)).
  - exact(native_steps r hs).
  - exact(projection_steps mode r hs).
  - exact(SourceCertificates.prop_irrel env m phi r fast_point hf).
  - exact(SourceCertificates.stuck_irrel env m phi r hf he hu).
Qed.
Lemma unit_certificate:forall mode fuel,Sound(pureKnot mode fuel)->forall d a b,
  CoreCertificates.structUnitCert(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Proof.
  intros mode fuel hs;exact(SourceUnitCertificate.sound env m phi mode fuel(io_sound _ hs)(whnf_sound _ hs)(defeq_sound _ hs)unit_types).
Qed.
Lemma eta_certificate:forall mode fuel,Sound(pureKnot mode fuel)->forall d a b,
  CoreCertificates.structEtaCert(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Proof.
  intros mode fuel hs;exact(SourceActiveEta.sound env m phi mode fuel eta_values(io_sound _ hs)(whnf_sound _ hs)(defeq_sound _ hs)).
Qed.
Lemma eager_verified : forall mode, verifiedChecks mode=true -> verifiedChecks (CoreDefEq.toEager mode)=true.
Proof. intros []; exact (fun h => h). Qed.
Theorem sound : forall fuel mode, verifiedChecks mode=true -> Sound (pureKnot mode fuel).
Proof.
  intro fuel; induction fuel using lt_wf_ind; intros mode hv.
  destruct fuel as [|fuel].
  - constructor; intros; discriminate.
  - assert (lower : forall k mode', k<=fuel -> verifiedChecks mode'=true -> Sound (pureKnot mode' k)).
    { intros k mode' hk hm; apply H; [lia|exact hm]. }
    pose proof (lower fuel mode (Nat.le_refl fuel) hv) as hs.
    assert (fallback : forall mode', verifiedChecks mode'=true -> forall d a b,
      CoreCertificates.proofIrrel (pureKnot mode' fuel) env d a b=ret true -> SourceClaims.DefEq env m phi d a b).
    { intros mode' hm d a b h; eapply SourcePropExecution.proof_irrel with (limit:=fuel); [ | |apply Nat.le_refl|exact h].
      - intros k depth e T hk he; exact (io_sound _ (lower k mode' hk hm) depth e T he).
      - intros k depth e e' hk he; exact (whnf_sound _ (lower k mode' hk hm) depth e e' he). }
    constructor.
    + intros cheap d e e' h; change (whnfCoreBody mode (pureKnot mode fuel) env cheap d e=ret e') in h.
      eapply SourceWhnf.core_body; [exact (core_sound _ hs)|exact (whnf_sound _ hs)|
        exact (iota_steps fuel mode hv lower)|exact (projection_steps mode _ hs)|exact h].
    + intros d e e' h; change (whnfBody (pureKnot mode fuel) env d e=ret e') in h.
      eapply SourceWhnf.body; [exact definition_scope|exact (core_sound _ hs)|exact (native_steps _ hs)|exact h].
    + intros d e T h; change (CoreInference.inferBody (pureKnot mode fuel) env d e=ret T) in h.
      eapply SourceInfer.body; [exact declaration_scope|exact (infer_sound _ hs)|exact (whnf_sound _ hs)|
        exact (defeq_sound _ hs)|exact (eager_sound _ hs)|exact projection_full|exact h].
    + intros d a b h; change (CoreDefEq.defeqBody mode (pureKnot mode fuel) env d a b=ret true) in h.
      exact (comparison_body mode _ hv hs (fallback mode hv)(unit_certificate mode fuel hs)(eta_certificate mode fuel hs) d a b h).
    + intros d a b h; rewrite eager_slot in h.
      pose proof (eager_verified mode hv) as he.
      exact (comparison_body (CoreDefEq.toEager mode) _ he (lower fuel _ (Nat.le_refl fuel) he)
        (fallback _ he)(unit_certificate _ fuel(lower fuel _ (Nat.le_refl fuel)he))(eta_certificate _ fuel(lower fuel _ (Nat.le_refl fuel)he)) d a b h).
    + intros d e T h; rewrite hereditary_io_slot in h.
      eapply SourceProjectionInferIO.body; [exact declaration_scope|exact (io_sound _ hs)|exact (whnf_sound _ hs)| |exact projection_scope|exact projection_types|exact h].
      intros depth A B out hr; exact (CoreRigid.whnf_forall mode fuel env depth A B out hr).
Qed.
End Knot.
End SourceActiveKnot.
Print Assumptions SourceActiveKnot.sound.
