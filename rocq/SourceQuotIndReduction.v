(** Actual Quot.ind firing yields a framed source reduction. Its interpreted
    result is proof-valued at every source universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame
  SourceContext SourceClaims SourceConstants SourceSpines IotaExecution QuotIota QuotIotaSound QuotIotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotIndReduction.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module E := QuotIotaExecution.
Definition rhs u := instantiateLevels [uParamName] [u] QuotIota.indRhs.
Lemma rhs_closed : forall u, hasFvar (rhs u)=false /\ bvarBound (rhs u)=0.
Proof. intros; split; reflexivity. Qed.
Section Execution.
Variable env : Env.
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_ind : Env_find env quotIndName=Some B.quotIndStored.
Theorem decompose : forall mode calls d u u' A R motive f A' R' a,
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a))=
  (ok <- IotaExecution.fireCheck mode (MajorPreparation.fullOps calls) env d
    (toConstantVal B.quotIndStored) 4 4 E.indRule (toConstantVal B.quotMkRaw) [u] [u']
    (E.indArgs u' A R motive f A' R' a) [A';R';a] ;;
    if ok then ret (Some (mkAppN (rhs u) [A;R;motive;f;a])) else ret None).
Proof.
  intros; cbn [MajorPreparation.runIota IotaExecution.iotaRec E.indArgs E.mkMajor mkAppN getAppFn getAppArgs].
  rewrite find_ind.
  cbn [B.quotIndStored B.pinRecParams B.quotIndRaw cv_lparams cv_type IotaExecution.peelPis isSome length Nat.eqb andb List.app Nat.add nth].
  rewrite MajorPreparation.prepareMajor_ctor by
    (unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite find_mk; reflexivity).
  cbn [bind ret]; unfold IotaExecution.iotaPrepared; cbn [getAppFn]; rewrite find_mk.
  cbn [map B.pinRuleParams B.quotMkRaw B.rule find Name_eqb getAppArgs rr_ctor rr_ctorParams rr_nfields Nat.eqb length List.app].
  rewrite Name_eqb_refl; reflexivity.
Qed.
Theorem success : forall mode calls d u u' A R motive f A' R' a reduct,
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a))=ret (Some reduct) ->
  reduct=mkAppN (rhs u) [A;R;motive;f;a].
Proof.
  intros; rewrite decompose in H; apply bind_ok in H as [ok [_ hr]].
  destruct ok; inversion hr; reflexivity.
Qed.
End Execution.
Lemma output_frame : forall d u u' A R motive f A' R' a,
  Frame d (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a)) ->
  Frame d (mkAppN (rhs u) [A;R;motive;f;a]).
Proof.
  intros d u u' A R motive f A' R' a hf.
  unfold E.indArgs,E.mkMajor in hf; apply SourceSpines.frame in hf as [_ hfs].
  repeat rewrite Forall_cons_iff in hfs; destruct hfs as [hA [hR [hM [hF [hm _]]]]].
  apply SourceSpines.frame in hm as [_ hms]; repeat rewrite Forall_cons_iff in hms.
  destruct hms as [_ [_ [ha _]]]; apply SourceSpines.frame; split.
  - apply SourceConstants.closed_frame; exact (proj1 (rhs_closed u)) || exact (proj2 (rhs_closed u)).
  - repeat rewrite Forall_cons_iff; split; [exact hA|]; split; [exact hR|]; split; [exact hM|]; split; [exact hF|]; split; [exact ha|constructor].
Qed.
Lemma output_leaves : forall u u' A R motive f A' R' a,
  LeavesSub (mkAppN (rhs u) [A;R;motive;f;a])
    (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a)).
Proof.
  intros u u' A R motive f A' R' a l hl.
  unfold E.indArgs,E.mkMajor; cbn [mkAppN fvarLeaves] in hl |- *.
  rewrite (SourceConstants.closed_leaves (rhs u) (proj1 (rhs_closed u))) in hl.
  repeat rewrite in_app_iff in *; cbn in *; tauto.
Qed.
Section Reduction.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_ind : Env_find env quotIndName=Some B.quotIndStored.
Hypothesis val_ind : forall psi, em_cval m quotIndName psi=@Quotients.quotIndV V C M.
Theorem induction : forall mode calls d u u' A R motive f A' R' a reduct,
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a))=ret (Some reduct) ->
  SourceClaims.Red env m phi d
    (mkAppN (EConst quotIndName [u]) (E.indArgs u' A R motive f A' R' a)) reduct.
Proof.
  intros mode calls d u u' A R motive f A' R' a reduct hr hf.
  pose proof (success env find_mk find_ind mode calls d u u' A R motive f A' R' a reduct hr) as he.
  subst reduct; split; [apply output_frame with (u':=u') (A':=A') (R':=R'); exact hf|split; [apply output_leaves|]].
  intros gamma rho hc hs hg hw hn; exfalso; apply hn.
  rewrite SourceSpines.reading.
  exact (@QuotIotaSound.ind_spine_is_point V C M H env m find_ind val_ind phi rho u _).
Qed.
End Reduction.
End SourceQuotIndReduction.
Print Assumptions SourceQuotIndReduction.induction.
