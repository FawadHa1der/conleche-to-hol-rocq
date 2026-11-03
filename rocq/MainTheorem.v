(** * MainTheorem.v: Environment Model Preservation, `model_exists`, and `no_False_declaration`
    Ported from:
    - whitepaper/Fragment/Decl.lean
    - whitepaper/Fragment/Consistency.lean
    - ConLeche/Model/Fold.lean
    - ConLeche/Model/Capstone.lean
    - ConLeche/MainTheorem.lean
    - ConLeche/Challenge.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import Kernel.
From ConLeche Require Import Frontend.
From ConLeche Require Import CoreBridge Omega NatModel.

Import ListNotations.

Section MainTheorems.

Context {V : Type} `{ST : SetTheory V}.

(** ** 1. The Empty Environment Model (`EnvModel_empty`) *)

Definition EnvModel_empty : EnvModel Env_empty.
Proof.
  refine (mkEnvModel Env_empty (fun _ _ => empty) _ _ _ _ _ _ _).
  - intros c psi1 psi2 _. reflexivity.
  - intros c ci Hfind. discriminate.
  - intros c HIn. contradiction.
  - intros c ci v Hfind. discriminate.
  - intros ci psi Hfind. discriminate.
  - intros ci psi Hfind. discriminate.
  - intros ci u phi A a b Hfind. discriminate.
Defined.

(** ** 2. Helper Lemmas for Extending `EnvModel` with a Fresh Constant *)

Theorem extend_cval_congr : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (n0 : Name) (val0 : (Name -> nat) -> V)
    (Hval0 : forall psi1 psi2, (forall n, psi1 n = psi2 n) -> val0 psi1 = val0 psi2)
    (c : Name) (psi1 psi2 : Name -> nat),
  (forall n, psi1 n = psi2 n) ->
  extend_cval cval n0 val0 c psi1 = extend_cval cval n0 val0 c psi2.
Proof.
  intros cval Hcongr n0 val0 Hval0 c psi1 psi2 Hpsi.
  unfold extend_cval.
  destruct (Name_eqb n0 c); [apply Hval0 | apply Hcongr]; exact Hpsi.
Qed.

Theorem extend_cval_same : forall (cval : Name -> (Name -> nat) -> V)
    (n0 : Name) (val0 : (Name -> nat) -> V) (psi : Name -> nat),
  extend_cval cval n0 val0 n0 psi = val0 psi.
Proof.
  intros cval n0 val0 psi. unfold extend_cval.
  rewrite Name_eqb_refl. reflexivity.
Qed.

Theorem Env_find_prepend_same : forall (env : Env) (ci : ConstantInfo),
  Env_find (mkEnv (ci :: env_consts env) (env_tables env)) (ci_name ci) = Some ci.
Proof.
  intros env ci. unfold Env_find. simpl.
  rewrite Name_eqb_refl. reflexivity.
Qed.

Theorem Env_find_prepend_inv : forall (env : Env) (ci ci_c : ConstantInfo) (c : Name),
  Env_find (mkEnv (ci :: env_consts env) (env_tables env)) c = Some ci_c ->
  (c = ci_name ci /\ ci_c = ci) \/
  (Name_eqb (ci_name ci) c = false /\ Env_find env c = Some ci_c).
Proof.
  intros env ci ci_c c Hfind.
  unfold Env_find in Hfind. simpl in Hfind.
  destruct (Name_eqb (ci_name ci) c) eqn:E.
  - apply Name_eqb_eq in E. inversion Hfind; subst.
    left. exact (conj eq_refl eq_refl).
  - right. exact (conj eq_refl Hfind).
Qed.

(** General preservation lemma when adding a fresh constant `ci` whose type and value
    satisfy the semantic model conditions *)
Theorem extend_EnvModel_general : forall (env : Env) (m : EnvModel env)
    (ci : ConstantInfo) (val0 : (Name -> nat) -> V),
  Env_find env (ci_name ci) = None ->
  (forall psi1 psi2, (forall n, psi1 n = psi2 n) -> val0 psi1 = val0 psi2) ->
  (forall (phi : Name -> nat) (rho : nat -> V),
    WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal ci)) /\
    IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal ci))) /\
    val0 phi ∈ˢ interp (em_cval m) env phi rho (cv_type (toConstantVal ci))) ->
  (forall (v : Expr),
    const_value ci = Some v ->
    forall (phi : Name -> nat) (rho : nat -> V),
      WellDenoted (em_cval m) env phi rho v /\
      val0 phi = interp (em_cval m) env phi rho v) ->
  (ci_name ci = falseName -> forall psi, val0 psi = empty) ->
  (ci_name ci = emptyName -> forall psi, val0 psi = empty) ->
  (ci_name ci = eqName ->
    forall (u : Level) (phi : Name -> nat) (A a b : V),
      A ∈ˢ typeU (Level_eval phi u) -> a ∈ˢ A -> b ∈ˢ A ->
      app (app (app (val0 (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b = eqv a b) ->
  EnvModel (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros env m ci val0 Hfresh Hval_congr Hty Hval Hfalse Hempty Heq.
  set (env' := mkEnv (ci :: env_consts env) (env_tables env)).
  set (cval' := extend_cval (em_cval m) (ci_name ci) val0).
  assert (Hcval'_congr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval' c psi1 = cval' c psi2).
  { apply extend_cval_congr; [exact (@em_cval_congr _ _ env m) | exact Hval_congr]. }
  refine (mkEnvModel env' cval' Hcval'_congr _ _ _ _ _ _).
  - (* em_type_ok *)
    intros c ci_c Hfind phi rho ls Hlen.
    pose proof Hfind as Hfind_copy.
    destruct (Env_find_prepend_inv env ci ci_c c Hfind_copy) as [[-> ->] | [Hne Hfind_old]].
    + (* New constant ci *)
      pose proof (Hty (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho) as [Hw [HT Hmem]].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0
                  (Level_substFn phi (cv_lparams (toConstantVal ci)) ls)
                  (cv_type (toConstantVal ci)) rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      rewrite <- Heq_int in HT, Hmem.
      rewrite <- (WellDenoted_instL cval' Hcval'_congr env' phi (cv_lparams (toConstantVal ci)) ls) in Hw'.
      rewrite <- (interp_instL cval' Hcval'_congr env' phi (cv_lparams (toConstantVal ci)) ls) in HT, Hmem.
      split; [exact Hw' | split; [exact HT |]].
      change (interp cval' env' phi rho (EConst (ci_name ci) ls)) with
        (match Env_find env' (ci_name ci) with
         | Some ci0 => cval' (ci_name ci) (Level_substFn phi (cv_lparams (toConstantVal ci0)) ls)
         | None => pt
         end).
      rewrite Hfind.
      unfold cval' at 1. rewrite extend_cval_same.
      exact Hmem.
    + (* Old constant in env *)
      destruct (@em_type_ok _ _ env m c ci_c Hfind_old phi rho ls Hlen) as [Hw [HT Hmem]].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0 phi
                  (instL (cv_lparams (toConstantVal ci_c)) ls (cv_type (toConstantVal ci_c)))
                  rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      rewrite <- Heq_int in HT, Hmem.
      split; [exact Hw' | split; [exact HT |]].
      change (interp cval' env' phi rho (EConst c ls)) with
        (match Env_find env' c with
         | Some ci0 => cval' c (Level_substFn phi (cv_lparams (toConstantVal ci0)) ls)
         | None => pt
         end).
      rewrite Hfind.
      change (interp (em_cval m) env phi rho (EConst c ls)) with
        (match Env_find env c with
         | Some ci0 => em_cval m c (Level_substFn phi (cv_lparams (toConstantVal ci0)) ls)
         | None => pt
         end) in Hmem.
      rewrite Hfind_old in Hmem.
      unfold cval' at 1. unfold extend_cval. rewrite Hne.
      exact Hmem.
  - (* em_mem *)
    intros c [<- | HIn] phi rho.
    + (* New constant ci *)
      destruct (Hty phi rho) as [Hw [_ Hmem]].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0 phi
                  (cv_type (toConstantVal ci)) rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      split; [exact Hw' |].
      rewrite Heq_int. unfold cval'. rewrite extend_cval_same.
      exact Hmem.
    + (* Old constant c in env *)
      destruct (@em_mem _ _ env m c HIn phi rho) as [Hw Hmem].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0 phi
                  (cv_type (toConstantVal c)) rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      split; [exact Hw' |].
      rewrite Heq_int.
      assert (Hne : Name_eqb (ci_name ci) (ci_name c) = false).
      { destruct (Name_eqb (ci_name ci) (ci_name c)) eqn:E; [| reflexivity].
        apply Name_eqb_eq in E.
        exfalso. revert Hfresh. unfold Env_find.
        rewrite E. clear -HIn.
        induction (env_consts env) as [| x xs IH]; simpl in *; [contradiction |].
        destruct HIn as [-> | HIn].
        - rewrite Name_eqb_refl. discriminate.
        - destruct (Name_eqb (ci_name x) (ci_name c)); [discriminate | exact (IH HIn)]. }
      unfold cval'. unfold extend_cval. rewrite Hne.
      exact Hmem.
  - (* em_unfold *)
    intros c ci_c v Hfind Hcv phi rho ls Hlen.
    destruct (Env_find_prepend_inv env ci ci_c c Hfind) as [[-> ->] | [Hne Hfind_old]].
    + (* New constant ci *)
      pose proof (Hval v Hcv (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho) as [Hw Heq_v].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0
                  (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) v rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      rewrite <- (WellDenoted_instL cval' Hcval'_congr env' phi (cv_lparams (toConstantVal ci)) ls) in Hw'.
      split; [exact Hw' |].
      rewrite (interp_instL cval' Hcval'_congr env' phi (cv_lparams (toConstantVal ci)) ls).
      rewrite Heq_int. unfold cval'. rewrite extend_cval_same.
      exact Heq_v.
    + (* Old constant in env *)
      destruct (@em_unfold _ _ env m c ci_c v Hfind_old Hcv phi rho ls Hlen) as [Hw Heq_v].
      destruct (interp_WellDenoted_extend (em_cval m) env ci val0 phi
                  (instL (cv_lparams (toConstantVal ci_c)) ls v) rho Hfresh Hw) as [Heq_int Hw'].
      fold cval' env' in Heq_int, Hw'.
      split; [exact Hw' |].
      rewrite Heq_int. unfold cval'. unfold extend_cval. rewrite Hne.
      exact Heq_v.
  - (* em_false_empty *)
    intros ci_f psi Hfind.
    destruct (Env_find_prepend_inv env ci ci_f falseName Hfind) as [[Hname_eq _] | [Hne Hfind_old]].
    + symmetry in Hname_eq. unfold cval'. rewrite <- Hname_eq at 1.
      rewrite extend_cval_same. exact (Hfalse Hname_eq psi).
    + unfold cval', extend_cval. rewrite Hne.
      exact (@em_false_empty _ _ env m ci_f psi Hfind_old).
  - (* em_empty_empty *)
    intros ci_e psi Hfind.
    destruct (Env_find_prepend_inv env ci ci_e emptyName Hfind) as [[Hname_eq _] | [Hne Hfind_old]].
    + symmetry in Hname_eq. unfold cval'. rewrite <- Hname_eq at 1.
      rewrite extend_cval_same. exact (Hempty Hname_eq psi).
    + unfold cval', extend_cval. rewrite Hne.
      exact (@em_empty_empty _ _ env m ci_e psi Hfind_old).
  - (* em_eq_law *)
    intros ci_eq u phi A a b Hfind HA Ha Hb.
    destruct (Env_find_prepend_inv env ci ci_eq eqName Hfind) as [[Hname_eq ->] | [Hne Hfind_old]].
    + symmetry in Hname_eq. unfold cval'. rewrite <- Hname_eq at 1.
      rewrite extend_cval_same. exact (Heq Hname_eq u phi A a b HA Ha Hb).
    + unfold cval', extend_cval. rewrite Hne.
      exact (@em_eq_law _ _ env m ci_eq u phi A a b Hfind_old HA Ha Hb).
Defined.

(** Extending `EnvModel` with a checked theorem/definition/opaque/recursor declaration *)
Theorem extend_EnvModel_checked : forall (fuel : nat) (env : Env) (m : EnvModel env)
    (ci : ConstantInfo) (val : Expr),
  let cv := toConstantVal ci in
  isReservedBasisName (cv_name cv) = false ->
  Env_find env (cv_name cv) = None ->
  checkClosedTypeAndVal fuel env (cv_type cv) val = true ->
  (forall v, const_value ci = Some v -> v = val) ->
  EnvModel (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros fuel env m ci val cv Hres Hfresh Hchk Hcv.
  set (rho0 := fun _ : nat => empty).
  set (val0 := fun psi : Name -> nat => interp (em_cval m) env psi rho0 val).
  apply (extend_EnvModel_general env m ci val0 Hfresh).
  - (* val0_congr *)
    intros psi1 psi2 Hpsi. unfold val0.
    exact (interp_phi_congr (em_cval m) (@em_cval_congr _ _ env m) env psi1 psi2 val rho0 Hpsi).
  - (* Hty *)
    intros phi rho.
    destruct (checkClosedTypeAndVal_sound fuel env (cv_type cv) val Hchk)
      as [HT0 [Hv0 [s [tv [u [HinfT [Hreds [Hinfv Hdeftv]]]]]]]].
    assert (Hsat0 : Sat (em_cval m) env phi [] rho) by exact I.
    pose proof (infer_sound env m phi [] (cv_type cv) s HinfT) as HsemT.
    pose proof (red_sound env m phi [] s (ESort u) Hreds) as Hsems.
    destruct (mem_typeU_of env m phi HsemT Hsems Hsat0) as [HwT HmemT].
    pose proof (IsTy_of_mem_typeU HmemT) as HTT.
    destruct (infer_sound env m phi [] val tv Hinfv rho Hsat0) as [Hwv [Hwtv [HTtv Hmemv]]].
    pose proof (defeq_sound env m phi [] tv (cv_type cv) Hdeftv rho Hsat0
                  Hwtv HwT (IsTy_ne_pt HTtv) (IsTy_ne_pt HTT)) as Heqtv.
    rewrite Heqtv in Hmemv.
    split; [exact HwT | split; [exact HTT |]].
    unfold val0.
    rewrite (interp_closed (em_cval m) env phi val rho0 rho Hv0).
    exact Hmemv.
  - (* Hval *)
    intros v Hv phi rho.
    destruct (checkClosedTypeAndVal_sound fuel env (cv_type cv) val Hchk)
      as [HT0 [Hv0 [s [tv [u [HinfT [Hreds [Hinfv Hdeftv]]]]]]]].
    pose proof (Hcv v Hv) as ->.
    assert (Hsat0 : Sat (em_cval m) env phi [] rho) by exact I.
    destruct (infer_sound env m phi [] val tv Hinfv rho Hsat0) as [Hwv _].
    split; [exact Hwv |].
    unfold val0.
    exact (interp_closed (em_cval m) env phi val rho0 rho Hv0).
  - (* Hfalse *)
    apply isReservedBasisName_false_iff in Hres as [Hnf _].
    intro Heq. exfalso. exact (Hnf Heq).
  - (* Hempty *)
    apply isReservedBasisName_false_iff in Hres as [_ [Hne _]].
    intro Heq. exfalso. exact (Hne Heq).
  - (* Heq *)
    apply isReservedBasisName_false_iff in Hres as [_ [_ Hneq]].
    intro Heq. exfalso. exact (Hneq Heq).
Defined.

(** Extending `EnvModel` with a type former or quotient declaration whose type is a sort `ESort u`
    (inhabited by `empty ∈ˢ typeU (Level_eval phi u)` / `lfpFamSet`) *)
Theorem extend_EnvModel_sortType : forall (env : Env) (m : EnvModel env) (ci : ConstantInfo),
  let cv := toConstantVal ci in
  isReservedBasisName (cv_name cv) = false ->
  Env_find env (cv_name cv) = None ->
  isSortExpr (cv_type cv) = true ->
  const_value ci = None ->
  EnvModel (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros env m ci cv Hres Hfresh Hsort Hnone.
  apply (extend_EnvModel_general env m ci (fun _ => empty) Hfresh).
  - intros _ _ _. reflexivity.
  - intros phi rho.
    destruct (isSortExpr_sound (cv_type cv) Hsort) as [u Hty_u].
    unfold cv in Hty_u. rewrite Hty_u.
    split; [exact I | split; [apply IsTy_typeU | apply empty_mem_typeU]].
  - intros v Hv. rewrite Hnone in Hv. discriminate.
  - apply isReservedBasisName_false_iff in Hres as [Hnf _].
    intro Heq. exfalso. exact (Hnf Heq).
  - apply isReservedBasisName_false_iff in Hres as [_ [Hne _]].
    intro Heq. exfalso. exact (Hne Heq).
  - apply isReservedBasisName_false_iff in Hres as [_ [_ Hneq]].
    intro Heq. exfalso. exact (Hneq Heq).
Defined.

(** Extending `EnvModel` with a type former, constructor, or quotient declaration whose type is a sort
    or a well-typed closed sort-ending Π-telescope (`checkSortTele`) *)
Theorem extend_EnvModel_sortTele : forall (fuel : nat) (env : Env) (m : EnvModel env) (ci : ConstantInfo),
  let cv := toConstantVal ci in
  isReservedBasisName (cv_name cv) = false ->
  Env_find env (cv_name cv) = None ->
  checkSortTele fuel env (cv_type cv) = true ->
  const_value ci = None ->
  EnvModel (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros fuel env m ci cv Hres Hfresh Hsort Hnone.
  unfold checkSortTele in Hsort.
  destruct (isSortExpr (cv_type cv)) eqn:HisSort.
  - exact (extend_EnvModel_sortType env m ci Hres Hfresh HisSort Hnone).
  - simpl in Hsort.
    set (rho0 := fun _ : nat => empty).
    set (val0 := fun psi : Name -> nat => sortTeleVal (em_cval m) env psi rho0 (cv_type cv)).
    apply (extend_EnvModel_general env m ci val0 Hfresh).
    + intros psi1 psi2 Hpsi. unfold val0.
      exact (sortTeleVal_phi_congr (em_cval m) (@em_cval_congr _ _ env m) env psi1 psi2 (cv_type cv) rho0 Hpsi).
    + intros phi rho.
      apply andb_true_iff in Hsort as [Htele Hchk].
      destruct (checkClosedType_sound fuel env (cv_type cv) Hchk) as [HT0 [s [u [HinfT Hreds]]]].
      assert (Hsat0 : Sat (em_cval m) env phi [] rho) by exact I.
      pose proof (infer_sound env m phi [] (cv_type cv) s HinfT) as HsemT.
      pose proof (red_sound env m phi [] s (ESort u) Hreds) as Hsems.
      destruct (mem_typeU_of env m phi HsemT Hsems Hsat0) as [HwT HmemT].
      pose proof (IsTy_of_mem_typeU HmemT) as HTT.
      split; [exact HwT | split; [exact HTT |]].
      unfold val0.
      rewrite (sortTeleVal_closed (em_cval m) env phi (cv_type cv) rho0 rho HT0).
      exact (sortTeleVal_mem (em_cval m) env phi (cv_type cv) rho Htele HwT).
    + intros v Hv. rewrite Hnone in Hv. discriminate.
    + apply isReservedBasisName_false_iff in Hres as [Hnf _].
      intro Heq. exfalso. exact (Hnf Heq).
    + apply isReservedBasisName_false_iff in Hres as [_ [Hne _]].
      intro Heq. exfalso. exact (Hne Heq).
    + apply isReservedBasisName_false_iff in Hres as [_ [_ Hneq]].
      intro Heq. exfalso. exact (Hneq Heq).
Defined.

(** Set-theoretic value of `Eq` (`eqVal`) and its model properties *)
Definition eqVal (psi : Name -> nat) : V :=
  lamV (typeU (psi uParamName))
    (fun A => lamV A (fun a => lamV A (fun b => eqv a b))).

Theorem eqVal_congr : forall psi1 psi2 : Name -> nat,
  (forall n, psi1 n = psi2 n) -> eqVal psi1 = eqVal psi2.
Proof.
  intros psi1 psi2 Hpsi. unfold eqVal.
  rewrite (Hpsi uParamName). reflexivity.
Qed.

Theorem eqCI_model_props : forall (env : Env) (m : EnvModel env)
    (phi : Name -> nat) (rho : nat -> V),
  WellDenoted (em_cval m) env phi rho eqType /\
  IsTy (interp (em_cval m) env phi rho eqType) /\
  eqVal phi ∈ˢ interp (em_cval m) env phi rho eqType.
Proof.
  intros env m phi rho.
  assert (H1 : WellDenoted (em_cval m) env phi rho eqType).
  { simpl. split; [exact I | split; [apply IsTy_typeU | split]].
    - intros A HA. pose proof (IsTy_of_mem_typeU HA) as HTA.
      split; [exact I | split; [exact HTA | split]].
      + intros a _. split; [exact I | split; [exact HTA | split]].
        * intros b _. exact I.
        * intros b _. apply (IsTy_typeU 0).
      + intros a _. apply IsTy_piV.
    - intros A _. apply IsTy_piV. }
  split; [exact H1 | split; [simpl; apply IsTy_piV |]].
  simpl. unfold eqVal.
  apply lamV_mem; [| intros A _; apply IsTy_piV].
  intros A HA. pose proof (IsTy_of_mem_typeU HA) as HTA.
  apply lamV_mem; [| intros a _; apply IsTy_piV].
  intros a Ha.
  apply lamV_mem; [| intros b _; apply (IsTy_typeU 0)].
  intros b Hb. apply eqv_mem_univ_zero.
Qed.

Theorem eqVal_Beta : forall (u : Level) (phi : Name -> nat) (A a b : V),
  A ∈ˢ typeU (Level_eval phi u) ->
  a ∈ˢ A ->
  b ∈ˢ A ->
  app (app (app (eqVal (Level_substFn phi [uParamName] [u])) A) a) b = eqv a b.
Proof.
  intros u phi A a b HA Ha Hb.
  unfold eqVal.
  assert (Hu : Level_substFn phi [uParamName] [u] uParamName = Level_eval phi u) by reflexivity.
  rewrite Hu.
  rewrite (app_lamV (fun X => lamV X (fun x => lamV X (fun y => eqv x y))) HA).
  rewrite (app_lamV (fun x => lamV A (fun y => eqv x y)) Ha).
  rewrite (app_lamV (fun y => eqv a y) Hb).
  reflexivity.
Qed.

End MainTheorems.

Section CoreMainTheorems.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.

(** ** 3. Single-Step and Multi-Step Declaration Model Preservation *)

Theorem checkDecl_preserves : forall (fuel : nat) (mode : CheckMode)
    (env env' : Env) (d : Declaration),
  EnvModel env ->
  checkDecl fuel mode env d = inr env' ->
  EnvModel env'.
Proof.
  intros fuel mode env env' d m Hchk.
  unfold checkDecl in Hchk.
  destruct (negb (verifiedChecks mode)); [discriminate |].
  destruct d as [cv | cv val hint | cv val | cv val | [| | | |] | block nP | qk cv];
    try discriminate.
  - (* DeclDefn *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (extend_EnvModel_checked fuel env m (CIDefn cv val hint) val Hres Hfresh Hok).
    intros v Hv. simpl in Hv. inversion Hv. reflexivity.
  - (* DeclThm *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (extend_EnvModel_checked fuel env m (CIThm cv) val Hres Hfresh Hok).
    intros v Hv. discriminate.
  - (* DeclOpaque *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (extend_EnvModel_checked fuel env m (CIAxiom cv) val Hres Hfresh Hok).
    intros v Hv. discriminate.
  - (* BasisEq *)
    destruct (Env_find env eqName) eqn:Hfresh; [discriminate |].
    inversion Hchk; subst env'.
    apply (extend_EnvModel_general env m eqCI eqVal Hfresh eqVal_congr).
    + intros phi rho. exact (eqCI_model_props env m phi rho).
    + intros v Hv. discriminate.
    + intro Heq. discriminate.
    + intro Heq. discriminate.
    + intros _ u phi A a b HA Ha Hb. exact (eqVal_Beta u phi A a b HA Ha Hb).
  - (* BasisNat *)
    destruct (Env_find env natName) eqn:Hfresh; [discriminate |].
    inversion Hchk; subst env'.
    apply (extend_EnvModel_general env m natCI (fun _ => Ordinals.omega C M) Hfresh).
    + intros _ _ _. reflexivity.
    + intros phi rho. split; [exact I | split; [exact (IsTy_typeU 1) |]].
      apply (@NatValues.omega_mem_typeU V C M H); discriminate.
    + intros v Hv. discriminate.
    + intro Heq. discriminate.
    + intro Heq. discriminate.
    + intro Heq. discriminate.
  - (* BasisEmpty *)
    destruct (Env_find env emptyName) eqn:Hfresh; [discriminate |].
    inversion Hchk; subst env'.
    apply (extend_EnvModel_general env m emptyCI (fun _ => empty) Hfresh).
    + intros _ _ _. reflexivity.
    + intros phi rho. split; [exact I | split; [exact (IsTy_typeU 1) |]].
      exact (empty_mem_typeU 1).
    + intros v Hv. discriminate.
    + intro Heq. discriminate.
    + intros _ _. reflexivity.
    + intro Heq. discriminate.
  - (* BasisFalse *)
    destruct (Env_find env falseName) eqn:Hfresh; [discriminate |].
    inversion Hchk; subst env'.
    apply (extend_EnvModel_general env m falseCI (fun _ => empty) Hfresh).
    + intros _ _ _. reflexivity.
    + intros phi rho. split; [exact I | split; [exact (IsTy_typeU 0) |]].
      exact (@empty_mem_univ V ST 0).
    + intros v Hv. discriminate.
    + intros _ _. reflexivity.
    + intro Heq. discriminate.
    + intro Heq. discriminate.
  - (* BasisQuot *)
    destruct (Env_find env quotName) eqn:Hfresh; [discriminate |].
    inversion Hchk; subst env'.
    exact (extend_EnvModel_sortType env m quotCI eq_refl Hfresh eq_refl eq_refl).
  - (* DeclInd *)
    destruct block as [| ci1 [| ci2 [| ci3 [| ci4 rest_b]]]]; try discriminate.
    + (* [CIInd cv caps] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort; [| discriminate].
      inversion Hchk; subst env'.
      exact (extend_EnvModel_sortTele defaultFuel env m (CIInd cv caps) Hres Hfresh Hsort eq_refl).
    + (* [CIInd cv caps; CIRec rcv majorIdx rulePrefix (rl :: rules)] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres1; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh1; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort1; [| discriminate].
      set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
      destruct (isReservedBasisName (cv_name rcv)) eqn:Hres2; [discriminate |].
      destruct (Env_find env1 (cv_name rcv)) eqn:Hfresh2; [discriminate |].
      destruct (checkClosedTypeAndVal fuel env1 (cv_type rcv) (rr_rhs rl)) eqn:Hok2;
        [| discriminate].
      inversion Hchk; subst env'.
      pose proof (extend_EnvModel_sortTele defaultFuel env m (CIInd cv caps) Hres1 Hfresh1 Hsort1 eq_refl) as m1.
      eapply (extend_EnvModel_checked fuel env1 m1
                (CIRec rcv majorIdx rulePrefix (rl :: rules)) (rr_rhs rl)
                Hres2 Hfresh2 Hok2).
      intros v Hv. simpl in Hv. inversion Hv. reflexivity.
    + (* [CIInd cv caps; CICtor ccv numParams numFields; CIRec rcv majorIdx rulePrefix (rl :: rules)] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | ccv numParams numFields | ? ? ? [| ? ?]]; try discriminate.
      destruct ci3 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres1; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh1; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort1; [| discriminate].
      set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
      destruct (isReservedBasisName (cv_name ccv)) eqn:Hres2; [discriminate |].
      destruct (Env_find env1 (cv_name ccv)) eqn:Hfresh2; [discriminate |].
      destruct (checkSortTele defaultFuel env1 (cv_type ccv)) eqn:Hsort2; [| discriminate].
      set (env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1)) in *.
      destruct (isReservedBasisName (cv_name rcv)) eqn:Hres3; [discriminate |].
      destruct (Env_find env2 (cv_name rcv)) eqn:Hfresh3; [discriminate |].
      destruct (checkClosedTypeAndVal fuel env2 (cv_type rcv) (rr_rhs rl)) eqn:Hok3;
        [| discriminate].
      inversion Hchk; subst env'.
      pose proof (extend_EnvModel_sortTele defaultFuel env m (CIInd cv caps) Hres1 Hfresh1 Hsort1 eq_refl) as m1.
      pose proof (extend_EnvModel_sortTele defaultFuel env1 m1 (CICtor ccv numParams numFields) Hres2 Hfresh2 Hsort2 eq_refl) as m2.
      eapply (extend_EnvModel_checked fuel env2 m2
                (CIRec rcv majorIdx rulePrefix (rl :: rules)) (rr_rhs rl)
                Hres3 Hfresh3 Hok3).
      intros v Hv. simpl in Hv. inversion Hv. reflexivity.
    + destruct ci1; try discriminate;
      destruct ci2 as [| | | | | ? ? ? [| ? ?]]; try discriminate;
      destruct ci3 as [| | | | | ? ? ? [| ? ?]]; discriminate.
  - (* DeclQuot *)
    destruct qk; try discriminate;
      (destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |];
       destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |];
       destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort; [| discriminate];
       inversion Hchk; subst env';
       exact (extend_EnvModel_sortTele defaultFuel env m (CIAxiom cv) Hres Hfresh Hsort eq_refl)).
Defined.

Theorem checkDeclsPure_go_preserves : forall (fuel : nat) (mode : CheckMode)
    (ds : list Declaration) (env envFinal : Env),
  EnvModel env ->
  checkDeclsPure_go fuel mode env ds = inr envFinal ->
  EnvModel envFinal.
Proof.
  intros fuel mode ds.
  induction ds as [| d rest IH]; intros env envFinal m Hgo; simpl in Hgo.
  - inversion Hgo; subst. exact m.
  - destruct (checkDecl fuel mode env d) as [err | env'] eqn:Hstep; [discriminate |].
    exact (IH env' envFinal (checkDecl_preserves fuel mode env env' d m Hstep) Hgo).
Defined.

Theorem checkDeclsPure_sound : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDeclsPure mode pins ds = inr env ->
  EnvModel env.
Proof.
  intros mode pins ds env Hchk.
  unfold checkDeclsPure in Hchk.
  destruct (isSortExpr (pin_div pins) && isSortExpr (pin_mod pins)); [| discriminate].
  exact (checkDeclsPure_go_preserves defaultFuel mode ds Env_empty env EnvModel_empty Hchk).
Defined.

Theorem checkDecls_sound : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDecls mode pins ds = inr env ->
  EnvModel env.
Proof.
  intros mode pins ds env Hchk.
  apply checkDecls_implies_checkDeclsPure in Hchk.
  exact (checkDeclsPure_sound mode pins ds env Hchk).
Defined.

(** ** 4. Main Result 1: `model_exists` (ConLeche/MainTheorem.lean:L49 & Challenge.lean:L199)
    Every environment accepted by `checkDecls ModeVerified` has a set-theoretic `Model`. *)

Theorem model_exists : forall (pins : NatOpPinSet) (ds : list Declaration) (env : Env),
  checkDecls ModeVerified pins ds = inr env ->
  inhabited (Model env).
Proof.
  intros pins ds env Hchk.
  constructor.
  apply Model_of_EnvModel.
  exact (checkDecls_sound ModeVerified pins ds env Hchk).
Qed.

(** ** 5. Consistency Corollaries (`no_constant_of_False`, `no_False_theorem_accepted`) *)

Theorem no_constant_of_False : forall (env : Env) (m : Model env) (c : ConstantInfo),
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros env m c HIn Hty.
  destruct (@model_mem _ _ env m c HIn (fun _ => 0) (fun _ => empty)) as [T [HD Hmem]].
  rewrite Hty in HD.
  pose proof (@model_false_empty _ _ env m (fun _ => 0) (fun _ => empty) T HD) as Heq.
  subst T.
  exact (not_mem_empty Hmem).
Qed.

Theorem no_constant_of_Empty : forall (env : Env) (m : EnvModel env) (c : ConstantInfo),
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros env m c HIn Hty.
  destruct (@em_mem _ _ env m c HIn (fun _ => 0) (fun _ => empty)) as [Hw Hmem].
  rewrite Hty in Hw, Hmem.
  simpl in Hw, Hmem.
  destruct Hw as [ci [Hfind _]].
  rewrite Hfind in Hmem.
  rewrite (@em_empty_empty _ _ env m ci _ Hfind) in Hmem.
  exact (not_mem_empty Hmem).
Qed.

Theorem no_proof_of_False_pure : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDeclsPure ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (Model_of_EnvModel (checkDeclsPure_sound ModeVerified pins ds env Hchk)) as m.
  exact (no_constant_of_False env m c HIn Hty).
Qed.

Theorem no_proof_of_Empty_pure : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDeclsPure ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (checkDeclsPure_sound ModeVerified pins ds env Hchk) as m.
  exact (no_constant_of_Empty env m c HIn Hty).
Qed.

Theorem no_proof_of_False_cached : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDecls ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (Model_of_EnvModel (checkDecls_sound ModeVerified pins ds env Hchk)) as m.
  exact (no_constant_of_False env m c HIn Hty).
Qed.

Theorem no_proof_of_Empty_cached : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDecls ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (checkDecls_sound ModeVerified pins ds env Hchk) as m.
  exact (no_constant_of_Empty env m c HIn Hty).
Qed.

Theorem no_False_theorem_accepted : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (n : Name) (ls : list Name) (v : Expr),
  In (DeclThm (mkConstantVal n ls (EConst falseName [])) v) ds ->
  checkDecls ModeVerified pins ds <> inr env.
Proof.
  intros pins ds env n ls v HIn Hchk.
  pose proof (checkDecls_thmDecl_const ModeVerified pins ds env
                (mkConstantVal n ls (EConst falseName [])) v Hchk HIn) as Hci.
  exact (no_proof_of_False_cached pins ds env
           (CIThm (mkConstantVal n ls (EConst falseName []))) Hchk Hci eq_refl).
Qed.

(** ** 6. Main Result 2: `no_False_declaration` (ConLeche/MainTheorem.lean:L113 & Challenge.lean:L221)
    The end-to-end pipeline (`builtinPreludeE >>= parseChunks >>= preparePrelude >>= checkDecls`)
    rejects any chunk stream matching the 4-line `lean4export` JSON template `jsonWithTheoremFalse`. *)

Definition runPipeline (chunks : list ByteArray) : KernelError + Env :=
  match builtinPreludeE with
  | inl e => inl e
  | inr (prelude, pins) =>
    match parseChunks chunks with
    | inl e => inl e
    | inr ds =>
      match preparePrelude prelude ds with
      | inl e => inl e
      | inr all => checkDecls ModeVerified pins all
      end
    end
  end.

Theorem no_False_declaration : forall (chunks : list ByteArray),
  jsonWithTheoremFalse chunks ->
  exists e : KernelError, runPipeline chunks = inl e.
Proof.
  intros chunks Hfalse.
  unfold runPipeline, builtinPreludeE.
  destruct (parseChunks chunks) as [e | ds] eqn:Hparse.
  - exists e. reflexivity.
  - destruct (preparePrelude builtinPreludeDecls ds) as [e | all] eqn:Hprep.
    + exists e. reflexivity.
    + destruct (checkDecls ModeVerified (mkNatOpPinSet 0 (ESort LZero) (ESort LZero)) all)
        as [e | env] eqn:Hchk.
      * exists e. reflexivity.
      * exfalso.
        destruct (parseChunks_jsonWithTheoremFalse chunks ds Hfalse Hparse) as [n [v HIn_ds]].
        pose proof (mem_preparePrelude builtinPreludeDecls ds all
                      (DeclThm (mkConstantVal n [] (EConst falseName [])) v)
                      Hprep (or_intror HIn_ds)) as HIn_all.
        exact (no_False_theorem_accepted
                 (mkNatOpPinSet 0 (ESort LZero) (ESort LZero))
                 all env n [] v HIn_all Hchk).
Qed.

End CoreMainTheorems.

(** Verification that all main theorems are completely axiom-free
    ("Closed under the global context"): *)
Print Assumptions lfpFamSet_eq.
Print Assumptions lfpFamSet_induction.
Print Assumptions Denotes_functional.
Print Assumptions kernel_sound.
Print Assumptions parseChunks_jsonWithTheoremFalse.
Print Assumptions model_exists.
Print Assumptions no_False_theorem_accepted.
Print Assumptions no_False_declaration.
