(** The source mutual induction with a hereditary iota interface. Actual
    checked major fabrication may use all smaller infer-only fuel instances.
    Fast proof-point soundness is derived from the installed syntax scope. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall MajorPreparation CoreLiterals CoreNative CoreReduction CoreInference
  CoreCertificates CoreDefEq CoreKnot CoreRigid PropRead SourceClaims SourceConstants
  SourceWhnf SourceCompare SourceInfer SourceInferIO SourceOffset SourcePropExecution
  SourceCertificates SourceDeclaration SourceNative NatOperationChecks NatOperationTyping
  SourceKnot SourceFastPoint.
Unset Implicit Arguments.
Module SourceHereditaryKnot.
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
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Hypothesis nat_capability : natLit_wf env -> CoreLiterals.natLitSupported env=true.
Hypothesis projection_full : forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T -> SourceClaims.Full env m phi d e te ->
  SourceClaims.Red env m phi d te te' -> SourceClaims.Full env m phi d (EProj sn i e) T.
Hypothesis projection_io : forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T -> SourceClaims.IO env m phi d e te ->
  SourceClaims.Red env m phi d te te' -> SourceClaims.IO env m phi d (EProj sn i e) T.
Hypothesis native_pins : forall c, Name_mem c CoreNative.binaryNames=true -> CoreNative.natOpStored env c=true ->
  NatOperationChecks.natOpGuard env c=true /\ NatOperationChecks.natOpStoredOk env c=true.
Hypothesis native_values : forall c, Name_mem c CoreNative.binaryNames=true -> CoreNative.natOpStored env c=true ->
  forall a b out, CoreNative.natOpResult c a b=Some out -> forall rho,
    WellDenoted (em_cval m) env phi rho out /\
    interp (em_cval m) env phi rho (EApp (EApp (EConst c nil) (ELit (LitNat a))) (ELit (LitNat b))) =
    interp (em_cval m) env phi rho out.
Local Abbreviation native_steps := (SourceKnot.native_steps env m phi native_pins native_values).
Hypothesis iota_steps : forall fuel mode, verifiedChecks mode=true ->
  (forall k mode', k<=fuel -> verifiedChecks mode'=true -> Sound(pureKnot mode' k)) -> forall d e e',
  MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some e') ->
  SourceClaims.Red env m phi d e e'.
Hypothesis projection_steps : forall mode r, verifiedChecks mode=true -> Sound r -> forall d sn i e e',
  reduceProjCore mode r env d sn i e=ret (Some e') -> SourceClaims.Red env m phi d (EProj sn i e) e'.
Local Definition fast_point := SourceFastPoint.positive env m phi declaration_scope definition_scope.
Hypothesis struct_eta : forall r, Sound r -> forall d a b,
  CoreCertificates.structEtaCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis struct_unit : forall r, Sound r -> forall d a b,
  CoreCertificates.structUnitCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Lemma comparison_body : forall mode r,
  verifiedChecks mode=true -> Sound r ->
  (forall d a b, CoreCertificates.proofIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b) ->
  forall d a b, CoreDefEq.defeqBody mode r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  exact(SourceKnot.comparison_body env m phi definition_scope nat_capability native_pins native_values
    projection_steps fast_point struct_eta struct_unit).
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
        exact (iota_steps fuel mode hv lower)|exact (projection_steps mode _ hv hs)|exact h].
    + intros d e e' h; change (whnfBody (pureKnot mode fuel) env d e=ret e') in h.
      eapply SourceWhnf.body; [exact definition_scope|exact (core_sound _ hs)|exact (native_steps _ hs)|exact h].
    + intros d e T h; change (CoreInference.inferBody (pureKnot mode fuel) env d e=ret T) in h.
      eapply SourceInfer.body; [exact declaration_scope|exact (infer_sound _ hs)|exact (whnf_sound _ hs)|
        exact (defeq_sound _ hs)|exact (eager_sound _ hs)|exact projection_full|exact h].
    + intros d a b h; change (CoreDefEq.defeqBody mode (pureKnot mode fuel) env d a b=ret true) in h.
      exact (comparison_body mode _ hv hs (fallback mode hv) d a b h).
    + intros d a b h; rewrite eager_slot in h.
      pose proof (eager_verified mode hv) as he.
      exact (comparison_body (CoreDefEq.toEager mode) _ he (lower fuel _ (Nat.le_refl fuel) he)
        (fallback _ he) d a b h).
    + intros d e T h; rewrite hereditary_io_slot in h.
      eapply SourceInferIO.body; [exact declaration_scope|exact (io_sound _ hs)|exact (whnf_sound _ hs)| |exact projection_io|exact h].
      intros depth A B out hr; exact (CoreRigid.whnf_forall mode fuel env depth A B out hr).
Qed.
End Knot.
End SourceHereditaryKnot.
Print Assumptions SourceHereditaryKnot.sound.
