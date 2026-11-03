(** Framed actual Quot.lift firing at every universe. The proof consumes the
    successful recursive full-check certificates in the Prop-capable branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics Frontend
  BasisSyntax LevelCompare BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceClaims SourceConstants SourceSpines SourceIotaCertificates IotaExecution
  QuotIota QuotIotaExecution SourceQuotCertificates SourceQuotExecution SourceQuotSpines.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotReduction.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module Q := Quotients.
Module E := QuotIotaExecution.
Definition rhs u v := instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs.
Lemma rhs_closed : forall u v, hasFvar (rhs u v)=false /\ bvarBound (rhs u v)=0.
Proof. intros; split; reflexivity. Qed.
Lemma selected : forall (P : Expr->Prop) A R D f h A' R' a,
  Forall P [A;R;D;f;h] -> Forall P [A';R';a] -> Forall P [A;R;D;f;h;a].
Proof. intros; repeat rewrite Forall_cons_iff in *; tauto. Qed.
Lemma output_frame : forall d u v u' A R D f h A' R' a,
  Frame d (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a)) ->
  Frame d (mkAppN (rhs u v) [A;R;D;f;h;a]).
Proof.
  intros d u v u' A R D f h A' R' a hf.
  unfold E.liftArgs,E.mkMajor in hf; apply SourceSpines.frame in hf as [_ hfs].
  repeat rewrite Forall_cons_iff in hfs; destruct hfs as [hA [hR [hD [hF [hH [hm _]]]]]].
  apply SourceSpines.frame in hm as [_ hms]; apply SourceSpines.frame; split.
  - apply SourceConstants.closed_frame; exact (proj1 (rhs_closed u v)) || exact (proj2 (rhs_closed u v)).
  - apply selected with (A':=A') (R':=R'); [repeat rewrite Forall_cons_iff; split; [exact hA|]; split; [exact hR|]; split; [exact hD|]; split; [exact hF|]; split; [exact hH|constructor]|exact hms].
Qed.
Lemma output_leaves : forall u v u' A R D f h A' R' a,
  LeavesSub (mkAppN (rhs u v) [A;R;D;f;h;a])
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a)).
Proof.
  intros u v u' A R D f h A' R' a l hl.
  unfold E.liftArgs,E.mkMajor; cbn [mkAppN fvarLeaves] in hl |- *.
  rewrite (SourceConstants.closed_leaves (rhs u v) (proj1 (rhs_closed u v))) in hl.
  repeat rewrite in_app_iff in *; cbn in *; tauto.
Qed.
Lemma output_reading : forall d u v A R D f h a,
  readAt d (mkAppN (rhs u v) [A;R;D;f;h;a])=
    mkAppN (instL [uParamName;vParamName] [u;v] QuotIota.liftRhs)
      [readAt d A;readAt d R;readAt d D;readAt d f;readAt d h;readAt d a].
Proof.
  intros; rewrite SourceSpines.reading; cbn [map]; unfold readAt at 1.
  rewrite closeN_of_no_fvar by exact (proj1 (rhs_closed u v)); unfold rhs; rewrite E.lift_levels; reflexivity.
Qed.
Section Reduction.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis find_quot : Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_eq : Env_find env eqName=Some eqCI.
Hypothesis find_lift : Env_find env quotLiftName=Some B.quotLiftStored.
Hypothesis find_ind : Env_find env quotIndName=Some B.quotIndStored.
Hypothesis find_sound : Env_find env quotSoundName=Some B.quotSoundRaw.
Hypothesis val_mk : forall psi, em_cval m quotMkName psi=@Q.quotMkV V C M H (psi uParamName).
Hypothesis val_lift : forall psi, em_cval m quotLiftName psi=@Q.quotLiftV V C M H (psi uParamName) (psi vParamName).
Variable calls : MajorPreparation.Calls.
Variable d : nat.
Hypothesis infer_calls : forall e T, opInfer (MajorPreparation.fullOps calls) env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls : forall x y, opDefEq (MajorPreparation.fullOps calls) env d x y=ret true -> SourceClaims.DefEq env m phi d x y.
Theorem lift : forall mode u v u' A R D f h A' R' a reduct,
  verifiedChecks mode=true ->
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a))=ret (Some reduct) ->
  SourceClaims.Red env m phi d
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a)) reduct.
Proof.
  intros mode u v u' A R D f h A' R' a reduct hv hr hf.
  destruct (SourceQuotExecution.success env find_mk find_lift mode calls d u v u' A R D f h A' R' a reduct hv hr) as [he hc].
  subst reduct; fold (rhs u v); split; [apply output_frame with (u':=u') (A':=A') (R':=R'); exact hf|split; [apply output_leaves|]].
  intros gamma rho hctx hsat hgr hw hn.
  assert (hg : SourceIotaCertificates.Good env m phi d gamma rho
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a))) by (exact (conj hf (conj hctx hgr))).
  apply SourceSpines.good in hg as [_ hargs]; unfold E.liftArgs in hargs.
  assert (hm : SourceIotaCertificates.Good env m phi d gamma rho (E.mkMajor u' A' R' a)).
  { apply (proj1 (Forall_forall _ _) hargs); simpl; tauto. }
  unfold E.mkMajor in hm; apply SourceSpines.good in hm as [_ hctor].
  assert (hguard : Level_eval phi u<>0 \/ (Level_eval phi u'=Level_eval phi u /\
    interp (em_cval m) env phi rho (readAt d A') ∈ˢ typeU (Level_eval phi u') /\
    interp (em_cval m) env phi rho (readAt d R') ∈ˢ @Q.relSpace V C M H (interp (em_cval m) env phi rho (readAt d A')) /\
    interp (em_cval m) env phi rho (readAt d a) ∈ˢ interp (em_cval m) env phi rho (readAt d A'))).
  { destruct (IotaExecution.iotaCase3 env E.liftRule (toConstantVal B.quotMkRaw) [u]) eqn:h3.
    - right; destruct (hc eq_refl) as [hl ht]; split.
      + pose proof (UniverseCompare.isEquivList_sound [u'] [u] hl phi) as he; inversion he; reflexivity.
      + exact (@SourceQuotCertificates.constructor_domains V C M H env m phi find_mk
          (MajorPreparation.fullOps calls) d gamma rho u' A' R' a infer_calls defeq_calls hsat hctor ht).
    - left; exact (SourceQuotExecution.case3_false env find_quot u phi h3). }
  rewrite output_reading.
  unfold E.liftArgs,E.mkMajor in hw,hn |- *.
  rewrite SourceSpines.reading in hw,hn |- *; cbn [map] in hw,hn |- *.
  change (WellDenoted (em_cval m) env phi rho
    (mkAppN (EConst quotLiftName [u;v])
      [readAt d A;readAt d R;readAt d D;readAt d f;readAt d h;
       mkAppN (EConst quotMkName [u']) [readAt d A';readAt d R';readAt d a]])) in hw.
  change (interp (em_cval m) env phi rho
    (mkAppN (EConst quotLiftName [u;v])
      [readAt d A;readAt d R;readAt d D;readAt d f;readAt d h;
       mkAppN (EConst quotMkName [u']) [readAt d A';readAt d R';readAt d a]])<>pt) in hn.
  exact (@SourceQuotSpines.reduction V C M H env m find_quot find_mk find_eq find_lift find_ind find_sound val_mk val_lift
    phi rho u v u' (readAt d A) (readAt d R) (readAt d D) (readAt d f) (readAt d h)
    (readAt d A') (readAt d R') (readAt d a) hw hn hguard).
Qed.
End Reduction.
End SourceQuotReduction.
Print Assumptions SourceQuotReduction.lift.
