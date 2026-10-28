(** * Kernel.v: Relational & Executable Kernel Typechecker and Soundness Proof
    Ported from:
    - whitepaper/Fragment/Rules.lean
    - whitepaper/Fragment/Sound.lean
    - whitepaper/Fragment/Decl.lean
    - ConLeche/Kernel/Checker.lean
    - ConLeche/Kernel/CheckDecl.lean
    - ConLeche/Cached/Installed.lean
    - ConLeche/Model/Fold.lean
    - ConLeche/Model/Capstone.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.

Import ListNotations.

(** ** 1. Relational Kernel Judgments: Red, DefEq, DefEqIn, Infer *)

Inductive Red (env : Env) : list Expr -> Expr -> Expr -> Prop :=
  | Red_refl : forall (Gamma : list Expr) (e : Expr),
      Red env Gamma e e
  | Red_trans : forall (Gamma : list Expr) (e1 e2 e3 : Expr),
      Red env Gamma e1 e2 ->
      Red env Gamma e2 e3 ->
      Red env Gamma e1 e3
  | Red_appFn : forall (Gamma : list Expr) (f f' a : Expr),
      Red env Gamma f f' ->
      Red env Gamma (EApp f a) (EApp f' a)
  | Red_beta : forall (Gamma : list Expr) (A b a : Expr),
      Red env Gamma (EApp (ELam A b) a) (inst0 b a)
  | Red_zeta : forall (Gamma : list Expr) (T v b : Expr),
      Red env Gamma (ELet T v b) (inst0 b v)
  | Red_delta : forall (Gamma : list Expr) (c : Name) (ls : list Level)
      (ci : ConstantInfo) (v : Expr),
      Env_find env c = Some ci ->
      const_value ci = Some v ->
      length ls = length (cv_lparams (toConstantVal ci)) ->
      Red env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v)
  | Red_iota : forall (Gamma : list Expr) (c : Name) (ls : list Level)
      (cv : ConstantVal) (majorIdx rulePrefix : nat) (rl : RecRule) (rules : list RecRule)
      (arg reduct : Expr),
      Env_find env c = Some (CIRec cv majorIdx rulePrefix (rl :: rules)) ->
      length ls = length (cv_lparams cv) ->
      Red env Gamma (EApp (instL (cv_lparams cv) ls (rr_rhs rl)) arg) reduct ->
      Red env Gamma (EApp (EConst c ls) arg) reduct
  | Red_iotaSpine : forall (Gamma : list Expr) (c : Name) (ls : list Level)
      (cv : ConstantVal) (majorIdx rulePrefix : nat) (rl : RecRule) (rules : list RecRule)
      (args : list Expr) (reduct : Expr),
      Env_find env c = Some (CIRec cv majorIdx rulePrefix (rl :: rules)) ->
      length ls = length (cv_lparams cv) ->
      Red env Gamma (mkAppN (instL (cv_lparams cv) ls (rr_rhs rl)) args) reduct ->
      Red env Gamma (mkAppN (EConst c ls) args) reduct
  | Red_quotLift : forall (Gamma : list Expr) (ls : list Level)
      (ci : ConstantInfo) (v arg reduct : Expr),
      Env_find env quotLiftName = Some ci ->
      const_value ci = Some v ->
      length ls = length (cv_lparams (toConstantVal ci)) ->
      Red env Gamma (EApp (instL (cv_lparams (toConstantVal ci)) ls v) arg) reduct ->
      Red env Gamma (EApp (EConst quotLiftName ls) arg) reduct
  | Red_quotLiftSpine : forall (Gamma : list Expr) (ls : list Level)
      (ci : ConstantInfo) (v : Expr) (args : list Expr) (reduct : Expr),
      Env_find env quotLiftName = Some ci ->
      const_value ci = Some v ->
      length ls = length (cv_lparams (toConstantVal ci)) ->
      Red env Gamma (mkAppN (instL (cv_lparams (toConstantVal ci)) ls v) args) reduct ->
      Red env Gamma (mkAppN (EConst quotLiftName ls) args) reduct
  | Red_natLit : forall (Gamma : list Expr) (n : nat) (T : Expr),
      Infer env Gamma (natLitToConstructor n) T ->
      Red env Gamma (ELit (LitNat n)) (natLitToConstructor n)
  | Red_strLit : forall (Gamma : list Expr) (s : list nat) (T : Expr),
      Infer env Gamma (strLitToConstructor s) T ->
      Red env Gamma (ELit (LitStr s)) (strLitToConstructor s)

with DefEq (env : Env) : list Expr -> Expr -> Expr -> Prop :=
  | DefEq_refl : forall (Gamma : list Expr) (a : Expr),
      DefEq env Gamma a a
  | DefEq_symm : forall (Gamma : list Expr) (a b : Expr),
      DefEq env Gamma a b ->
      DefEq env Gamma b a
  | DefEq_redL : forall (Gamma : list Expr) (a a' b : Expr),
      Red env Gamma a a' ->
      DefEq env Gamma a' b ->
      DefEq env Gamma a b
  | DefEq_sort : forall (Gamma : list Expr) (u v : Level),
      Level_isEquiv u v = true ->
      DefEq env Gamma (ESort u) (ESort v)
  | DefEq_const : forall (Gamma : list Expr) (c : Name) (ls ls' : list Level),
      Level_isEquivList ls ls' = true ->
      DefEq env Gamma (EConst c ls) (EConst c ls')
  | DefEq_app : forall (Gamma : list Expr) (f1 a1 f2 a2 : Expr),
      DefEq env Gamma f1 f2 ->
      DefEq env Gamma a1 a2 ->
      DefEq env Gamma (EApp f1 a1) (EApp f2 a2)
  | DefEq_appIn : forall (Gamma : list Expr) (f1 a1 f2 a2 tf S B : Expr),
      DefEq env Gamma f1 f2 ->
      Infer env Gamma f1 tf ->
      Red env Gamma tf (EForall S B) ->
      DefEqIn env Gamma S a1 a2 ->
      DefEq env Gamma (EApp f1 a1) (EApp f2 a2)
  | DefEq_pi : forall (Gamma : list Expr) (A1 B1 A2 B2 : Expr),
      DefEq env Gamma A1 A2 ->
      DefEq env (A2 :: Gamma) B1 B2 ->
      DefEq env Gamma (EForall A1 B1) (EForall A2 B2)
  | DefEq_lam : forall (Gamma : list Expr) (A1 b1 A2 b2 t1 t2 : Expr),
      DefEq env Gamma A1 A2 ->
      DefEq env (A2 :: Gamma) b1 b2 ->
      Infer env (A2 :: Gamma) b1 t1 ->
      Infer env (A2 :: Gamma) b2 t2 ->
      DefEq env (A2 :: Gamma) t1 t2 ->
      DefEq env Gamma (ELam A1 b1) (ELam A2 b2)
  | DefEq_lamProp : forall (Gamma : list Expr) (A1 b1 A2 b2 s : Expr) (u : Level),
      DefEq env Gamma A1 A2 ->
      DefEq env (A2 :: Gamma) b1 b2 ->
      Infer env Gamma A2 s ->
      Red env Gamma s (ESort u) ->
      Level_isEquiv u LZero = true ->
      DefEq env Gamma (ELam A1 b1) (ELam A2 b2)
  | DefEq_lamConst : forall (Gamma : list Expr) (A1 b1 A2 b2 : Expr),
      DefEq env Gamma A1 A2 ->
      DefEq env (A2 :: Gamma) b1 b2 ->
      usesVar 0 b1 = false ->
      usesVar 0 b2 = false ->
      DefEq env Gamma (ELam A1 b1) (ELam A2 b2)
  | DefEq_eta : forall (Gamma : list Expr) (A1 b1 b tb A2 B t1 : Expr),
      Infer env Gamma b tb ->
      Red env Gamma tb (EForall A2 B) ->
      DefEq env Gamma A2 A1 ->
      DefEq env (A1 :: Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
      Infer env (A1 :: Gamma) b1 t1 ->
      DefEq env (A1 :: Gamma) t1 B ->
      DefEq env Gamma (ELam A1 b1) b
  | DefEq_etaProp : forall (Gamma : list Expr) (A1 b1 b tb A2 B s : Expr) (u : Level),
      Infer env Gamma b tb ->
      Red env Gamma tb (EForall A2 B) ->
      DefEq env Gamma A2 A1 ->
      DefEq env (A1 :: Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
      Infer env Gamma A1 s ->
      Red env Gamma s (ESort u) ->
      Level_isEquiv u LZero = true ->
      DefEq env Gamma (ELam A1 b1) b
  | DefEq_proofIrrel : forall (Gamma : list Expr) (a ta tta b : Expr) (u : Level),
      Infer env Gamma a ta ->
      Infer env Gamma ta tta ->
      Red env Gamma tta (ESort u) ->
      Level_isEquiv u LZero = true ->
      DefEq env Gamma a b

with DefEqIn (env : Env) : list Expr -> Expr -> Expr -> Expr -> Prop :=
  | DefEqIn_of : forall (Gamma : list Expr) (T a b : Expr),
      DefEq env Gamma a b ->
      DefEqIn env Gamma T a b
  | DefEqIn_symm : forall (Gamma : list Expr) (T a b : Expr),
      DefEqIn env Gamma T a b ->
      DefEqIn env Gamma T b a
  | DefEqIn_lam : forall (Gamma : list Expr) (T D E A1 b1 A2 b2 : Expr),
      Red env Gamma T (EForall D E) ->
      DefEqIn env (A2 :: Gamma) E b1 b2 ->
      DefEqIn env Gamma T (ELam A1 b1) (ELam A2 b2)
  | DefEqIn_eta : forall (Gamma : list Expr) (T D E A1 b1 b : Expr),
      Red env Gamma T (EForall D E) ->
      DefEqIn env (A1 :: Gamma) E b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
      DefEqIn env Gamma T (ELam A1 b1) b

with Infer (env : Env) : list Expr -> Expr -> Expr -> Prop :=
  | Infer_bvar : forall (Gamma : list Expr) (i : nat) (A : Expr),
      nth_error Gamma i = Some A ->
      Infer env Gamma (EBVar i) (liftN (S i) 0 A)
  | Infer_sort : forall (Gamma : list Expr) (u : Level),
      Infer env Gamma (ESort u) (ESort (LSucc u))
  | Infer_const : forall (Gamma : list Expr) (c : Name) (ls : list Level) (ci : ConstantInfo),
      Env_find env c = Some ci ->
      length ls = length (cv_lparams (toConstantVal ci)) ->
      Infer env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))
  | Infer_app : forall (Gamma : list Expr) (f a tf A B ta : Expr),
      Infer env Gamma f tf ->
      Red env Gamma tf (EForall A B) ->
      Infer env Gamma a ta ->
      DefEq env Gamma ta A ->
      Infer env Gamma (EApp f a) (inst0 B a)
  | Infer_lam : forall (Gamma : list Expr) (A b s bt : Expr) (u : Level),
      Infer env Gamma A s ->
      Red env Gamma s (ESort u) ->
      Infer env (A :: Gamma) b bt ->
      Infer env Gamma (ELam A b) (EForall A bt)
  | Infer_pi : forall (Gamma : list Expr) (A B s t : Expr) (u v : Level),
      Infer env Gamma A s ->
      Red env Gamma s (ESort u) ->
      Infer env (A :: Gamma) B t ->
      Red env (A :: Gamma) t (ESort v) ->
      Infer env Gamma (EForall A B) (ESort (LIMax u v))
  | Infer_letE : forall (Gamma : list Expr) (T v b s tv B : Expr) (u : Level),
      Infer env Gamma T s ->
      Red env Gamma s (ESort u) ->
      Infer env Gamma v tv ->
      DefEq env Gamma tv T ->
      Infer env Gamma (inst0 b v) B ->
      Infer env Gamma (ELet T v b) B
  | Infer_litNat : forall (Gamma : list Expr) (n : nat) (T : Expr),
      natLit_wf env ->
      Infer env Gamma (natLitToConstructor n) T ->
      Infer env Gamma (ELit (LitNat n)) T
  | Infer_litStr : forall (Gamma : list Expr) (s : list nat) (T : Expr),
      strLit_wf env ->
      Infer env Gamma (strLitToConstructor s) T ->
      Infer env Gamma (ELit (LitStr s)) T.

Scheme Red_mut := Induction for Red Sort Prop
  with DefEq_mut := Induction for DefEq Sort Prop
  with DefEqIn_mut := Induction for DefEqIn Sort Prop
  with Infer_mut := Induction for Infer Sort Prop.

Combined Scheme Kernel_mutind from Red_mut, DefEq_mut, DefEqIn_mut, Infer_mut.

Theorem DefEq_redLR : forall (env : Env) (Gamma : list Expr) (a a' b b' : Expr),
  Red env Gamma a a' ->
  Red env Gamma b b' ->
  DefEq env Gamma a' b' ->
  DefEq env Gamma a b.
Proof.
  intros env Gamma a a' b b' Ha Hb Hab.
  eapply DefEq_redL; [exact Ha |].
  apply DefEq_symm.
  eapply DefEq_redL; [exact Hb |].
  apply DefEq_symm.
  exact Hab.
Qed.

(** ** 2. Per-Rule Semantic Soundness Lemmas (whitepaper/Fragment/Sound.lean) *)

Section RuleSoundness.

Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).

Theorem fn_ne_pt : forall {f a : Expr} {rho : nat -> V},
  interp (em_cval m) env phi rho (EApp f a) <> pt ->
  interp (em_cval m) env phi rho f <> pt.
Proof.
  intros f a rho Hne Hf. apply Hne. simpl. rewrite Hf, app_pt. reflexivity.
Qed.

Theorem Red_refl_sound : forall (Gamma : list Expr) (e : Expr),
  RedSem m phi Gamma e e.
Proof.
  intros Gamma e rho Hsat Hw Hne. split; [exact Hw | reflexivity].
Qed.

Theorem Red_trans_sound : forall {Gamma : list Expr} {e1 e2 e3 : Expr},
  RedSem m phi Gamma e1 e2 ->
  RedSem m phi Gamma e2 e3 ->
  RedSem m phi Gamma e1 e3.
Proof.
  intros Gamma e1 e2 e3 H1 H2 rho Hsat Hw1 Hne1.
  destruct (H1 rho Hsat Hw1 Hne1) as [Hw2 Heq12].
  assert (Hne2 : interp (em_cval m) env phi rho e2 <> pt) by congruence.
  destruct (H2 rho Hsat Hw2 Hne2) as [Hw3 Heq23].
  split; [exact Hw3 | congruence].
Qed.

Theorem Red_appFn_sound : forall {Gamma : list Expr} {f f' : Expr} (a : Expr),
  RedSem m phi Gamma f f' ->
  RedSem m phi Gamma (EApp f a) (EApp f' a).
Proof.
  intros Gamma f f' a Hf rho Hsat Hw Hne.
  simpl in Hw. destruct Hw as [Hwf [Hwa [p [A [B [Hslot [Hmem [Hp HT]]]]]]]].
  pose proof (fn_ne_pt Hne) as Hnef.
  destruct (Hf rho Hsat Hwf Hnef) as [Hwf' Heqf].
  split.
  - simpl. split; [exact Hwf' | split; [exact Hwa |]].
    exists p, A, B. rewrite <- Heqf.
    exact (conj Hslot (conj Hmem (conj Hp HT))).
  - simpl. rewrite Heqf. reflexivity.
Qed.

Theorem Red_beta_sound : forall (Gamma : list Expr) (A b a : Expr),
  RedSem m phi Gamma (EApp (ELam A b) a) (inst0 b a).
Proof.
  intros Gamma A b a rho Hsat Hw Hne.
  simpl in Hw.
  destruct Hw as [[HwA [HTA [Hwb [B [Hfib _]]]]] [Hwa [p [A' [B' [Hslot [Hmem [_ _]]]]]]]].
  pose proof (fn_ne_pt Hne) as Hlam.
  simpl in Hlam.
  pose proof (lamV_eq_graph Hlam) as Hval.
  destruct p.
  - exfalso. apply Hlam. exact (eq_pt_of_mem_piR_true Hslot).
  - assert (Hown : lamV (interp (em_cval m) env phi rho A)
                     (fun x => interp (em_cval m) env phi (push x rho) b)
                   ∈ˢ piR false (interp (em_cval m) env phi rho A) B).
    { rewrite Hval. simpl. apply graph_mem_piSet. exact Hfib. }
    simpl in Hslot.
    pose proof (piR_dom_unique Hown Hslot) as HeqA.
    assert (HaA : interp (em_cval m) env phi rho a ∈ˢ interp (em_cval m) env phi rho A).
    { rewrite HeqA. exact Hmem. }
    split.
    + apply (@WellDenoted_inst0 _ _ (em_cval m) env phi b a rho Hwa).
      exact (Hwb _ HaA).
    + simpl. rewrite (app_lamV (fun x => interp (em_cval m) env phi (push x rho) b) HaA).
      symmetry. apply interp_inst0.
Qed.

Theorem Red_zeta_sound : forall (Gamma : list Expr) (T v b : Expr),
  RedSem m phi Gamma (ELet T v b) (inst0 b v).
Proof.
  intros Gamma T v b rho _ [Hwv Hwb] _.
  split.
  - apply (@WellDenoted_inst0 _ _ (em_cval m) env phi b v rho Hwv). exact Hwb.
  - apply interp_zeta.
Qed.

Theorem Red_delta_sound : forall (Gamma : list Expr) {c : Name} {ls : list Level}
    {ci : ConstantInfo} {v : Expr},
  Env_find env c = Some ci ->
  const_value ci = Some v ->
  length ls = length (cv_lparams (toConstantVal ci)) ->
  RedSem m phi Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v).
Proof.
  intros Gamma c ls ci v Hfind Hval Hlen rho _ _ _.
  destruct (@em_unfold _ _ env m c ci v Hfind Hval phi rho ls Hlen) as [Hw Heq].
  split; [exact Hw |].
  simpl. rewrite Hfind. exact Heq.
Qed.

Theorem DefEq_refl_sound : forall (Gamma : list Expr) (a : Expr),
  DefEqSem m phi Gamma a a.
Proof.
  intros Gamma a rho _ _ _ _ _. reflexivity.
Qed.

Theorem DefEq_symm_sound : forall {Gamma : list Expr} {a b : Expr},
  DefEqSem m phi Gamma a b ->
  DefEqSem m phi Gamma b a.
Proof.
  intros Gamma a b H rho Hsat Hwb Hwa Hneb Hnea.
  symmetry. exact (H rho Hsat Hwa Hwb Hnea Hneb).
Qed.

Theorem DefEq_redL_sound : forall {Gamma : list Expr} {a a' b : Expr},
  RedSem m phi Gamma a a' ->
  DefEqSem m phi Gamma a' b ->
  DefEqSem m phi Gamma a b.
Proof.
  intros Gamma a a' b Hred Hdef rho Hsat Hwa Hwb Hnea Hneb.
  destruct (Hred rho Hsat Hwa Hnea) as [Hwa' Heqa].
  assert (Hnea' : interp (em_cval m) env phi rho a' <> pt) by congruence.
  rewrite Heqa.
  exact (Hdef rho Hsat Hwa' Hwb Hnea' Hneb).
Qed.

Theorem DefEq_sort_sound : forall (Gamma : list Expr) {u v : Level},
  Level_isEquiv u v = true ->
  DefEqSem m phi Gamma (ESort u) (ESort v).
Proof.
  intros Gamma u v Heq rho _ _ _ _ _.
  simpl. f_equal. apply Level_isEquiv_sound. exact Heq.
Qed.

Theorem DefEq_const_sound : forall (Gamma : list Expr) (c : Name) {ls ls' : list Level},
  Level_isEquivList ls ls' = true ->
  DefEqSem m phi Gamma (EConst c ls) (EConst c ls').
Proof.
  intros Gamma c ls ls' Heq rho _ _ _ _ _.
  simpl. destruct (Env_find env c) as [ci |]; [| reflexivity].
  apply (@em_cval_congr _ _ env m).
  intro n. apply Level_substFn_congr. exact Heq.
Qed.

Theorem DefEq_pi_sound : forall {Gamma : list Expr} {A1 B1 A2 B2 : Expr},
  DefEqSem m phi Gamma A1 A2 ->
  DefEqSem m phi (A2 :: Gamma) B1 B2 ->
  DefEqSem m phi Gamma (EForall A1 B1) (EForall A2 B2).
Proof.
  intros Gamma A1 B1 A2 B2 HA HB rho Hsat
    [HwA1 [HTA1 [HwB1 HTB1]]] [HwA2 [HTA2 [HwB2 HTB2]]] _ _.
  pose proof (HA rho Hsat HwA1 HwA2 (IsTy_ne_pt HTA1) (IsTy_ne_pt HTA2)) as HeqA.
  simpl. rewrite HeqA.
  apply piV_congr. intros x Hx.
  assert (Hx1 : x ∈ˢ interp (em_cval m) env phi rho A1) by (rewrite HeqA; exact Hx).
  assert (Hsat' : Sat (em_cval m) env phi (A2 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA2 (conj HTA2 Hx))). }
  exact (HB (push x rho) Hsat' (HwB1 x Hx1) (HwB2 x Hx)
            (IsTy_ne_pt (HTB1 x Hx1)) (IsTy_ne_pt (HTB2 x Hx))).
Qed.

Theorem DefEq_lam_sound : forall {Gamma : list Expr} {A1 b1 A2 b2 t1 t2 : Expr},
  DefEqSem m phi Gamma A1 A2 ->
  DefEqSem m phi (A2 :: Gamma) b1 b2 ->
  InferSem m phi (A2 :: Gamma) b1 t1 ->
  InferSem m phi (A2 :: Gamma) b2 t2 ->
  DefEqSem m phi (A2 :: Gamma) t1 t2 ->
  DefEqSem m phi Gamma (ELam A1 b1) (ELam A2 b2).
Proof.
  intros Gamma A1 b1 A2 b2 t1 t2 HA Hb Ht1 Ht2 Ht rho Hsat
    [HwA1 [HTA1 _]] [HwA2 [HTA2 _]] _ _.
  pose proof (HA rho Hsat HwA1 HwA2 (IsTy_ne_pt HTA1) (IsTy_ne_pt HTA2)) as HeqA.
  simpl. rewrite HeqA.
  apply lamV_congr. intros x Hx.
  assert (Hsat' : Sat (em_cval m) env phi (A2 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA2 (conj HTA2 Hx))). }
  destruct (Ht1 (push x rho) Hsat') as [Hwb1 [Hwt1 [HTt1 Hmem1]]].
  destruct (Ht2 (push x rho) Hsat') as [Hwb2 [Hwt2 [HTt2 Hmem2]]].
  pose proof (Ht (push x rho) Hsat' Hwt1 Hwt2 (IsTy_ne_pt HTt1) (IsTy_ne_pt HTt2)) as Heqt.
  rewrite Heqt in Hmem1.
  apply (IsTy_eq_of_ne_pt HTt2 Hmem1 Hmem2).
  exact (Hb (push x rho) Hsat' Hwb1 Hwb2).
Qed.

Theorem app_slot : forall {f a : Expr} {rho : nat -> V},
  WellDenoted (em_cval m) env phi rho (EApp f a) ->
  interp (em_cval m) env phi rho (EApp f a) <> pt ->
  exists (A : V) (B : V -> V),
    interp (em_cval m) env phi rho f ∈ˢ piSet A B /\
    interp (em_cval m) env phi rho a ∈ˢ A /\
    IsTy A.
Proof.
  intros f a rho [_ [_ [p [A [B [Hslot [Hmem [_ HT]]]]]]]] Hne.
  destruct p.
  - exfalso. apply (fn_ne_pt Hne). exact (eq_pt_of_mem_piR_true Hslot).
  - exists A, B. exact (conj Hslot (conj Hmem (HT eq_refl))).
Qed.

Theorem DefEq_app_sound : forall {Gamma : list Expr} {f1 a1 f2 a2 : Expr},
  DefEqSem m phi Gamma f1 f2 ->
  DefEqSem m phi Gamma a1 a2 ->
  DefEqSem m phi Gamma (EApp f1 a1) (EApp f2 a2).
Proof.
  intros Gamma f1 a1 f2 a2 Hf Ha rho Hsat Hw1 Hw2 Hne1 Hne2.
  destruct (app_slot Hw1 Hne1) as [A1 [B1 [Hs1 [Hm1 HTA1]]]].
  destruct (app_slot Hw2 Hne2) as [A2 [B2 [Hs2 [Hm2 _]]]].
  destruct Hw1 as [Hwf1 [Hwa1 _]].
  destruct Hw2 as [Hwf2 [Hwa2 _]].
  pose proof (Hf rho Hsat Hwf1 Hwf2 (fn_ne_pt Hne1) (fn_ne_pt Hne2)) as HeqF.
  rewrite <- HeqF in Hs2.
  pose proof (piSet_dom_unique Hs1 Hs2) as HeqA.
  rewrite <- HeqA in Hm2.
  assert (Heqa : interp (em_cval m) env phi rho a1 = interp (em_cval m) env phi rho a2).
  { apply (IsTy_eq_of_ne_pt HTA1 Hm1 Hm2).
    exact (Ha rho Hsat Hwa1 Hwa2). }
  simpl. rewrite HeqF, Heqa. reflexivity.
Qed.

Theorem Infer_bvar_sound : forall {Gamma : list Expr} {i : nat} {A : Expr},
  nth_error Gamma i = Some A ->
  InferSem m phi Gamma (EBVar i) (liftN (S i) 0 A).
Proof.
  intros Gamma i A Hnth rho Hsat.
  destruct (@Sat_get _ _ (em_cval m) env phi Gamma i A rho Hsat Hnth) as [Hw [HT Hmem]].
  split; [exact I |].
  split; [apply WellDenoted_liftN; exact Hw |].
  rewrite interp_liftN.
  exact (conj HT Hmem).
Qed.

Theorem Infer_sort_sound : forall (Gamma : list Expr) (u : Level),
  InferSem m phi Gamma (ESort u) (ESort (LSucc u)).
Proof.
  intros Gamma u rho _.
  split; [exact I | split; [exact I | split]].
  - exact (IsTy_typeU (S (Level_eval phi u))).
  - exact (typeU_mem_typeU_succ (Level_eval phi u)).
Qed.

Theorem Infer_const_sound : forall (Gamma : list Expr) {c : Name} {ls : list Level} {ci : ConstantInfo},
  Env_find env c = Some ci ->
  length ls = length (cv_lparams (toConstantVal ci)) ->
  InferSem m phi Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))).
Proof.
  intros Gamma c ls ci Hfind Hlen rho _.
  destruct (@em_type_ok _ _ env m c ci Hfind phi rho ls Hlen) as [Hw [HT Hmem]].
  split.
  - simpl. exists ci. exact (conj Hfind Hlen).
  - exact (conj Hw (conj HT Hmem)).
Qed.

Theorem mem_typeU_of : forall {Gamma : list Expr} {A s : Expr} {u : Level} {rho : nat -> V},
  InferSem m phi Gamma A s ->
  RedSem m phi Gamma s (ESort u) ->
  Sat (em_cval m) env phi Gamma rho ->
  WellDenoted (em_cval m) env phi rho A /\
  interp (em_cval m) env phi rho A ∈ˢ typeU (Level_eval phi u).
Proof.
  intros Gamma A s u rho HA Hu Hsat.
  destruct (HA rho Hsat) as [HwA [Hws [HTs Hmem]]].
  destruct (Hu rho Hsat Hws (IsTy_ne_pt HTs)) as [_ Heqs].
  rewrite Heqs in Hmem. simpl in Hmem.
  exact (conj HwA Hmem).
Qed.

Theorem Infer_pi_sound : forall {Gamma : list Expr} {A B s t : Expr} {u v : Level},
  InferSem m phi Gamma A s ->
  RedSem m phi Gamma s (ESort u) ->
  InferSem m phi (A :: Gamma) B t ->
  RedSem m phi (A :: Gamma) t (ESort v) ->
  InferSem m phi Gamma (EForall A B) (ESort (LIMax u v)).
Proof.
  intros Gamma A B s t u v HA Hu HB Hv rho Hsat.
  destruct (mem_typeU_of HA Hu Hsat) as [HwA HmemA].
  pose proof (IsTy_of_mem_typeU HmemA) as HTA.
  assert (Hbody : forall x, x ∈ˢ interp (em_cval m) env phi rho A ->
    WellDenoted (em_cval m) env phi (push x rho) B /\
    interp (em_cval m) env phi (push x rho) B ∈ˢ typeU (Level_eval phi v)).
  { intros x Hx.
    apply (mem_typeU_of HB Hv).
    apply Sat_cons. exact (conj Hsat (conj HwA (conj HTA Hx))). }
  split; [| split; [exact I | split]].
  - simpl. split; [exact HwA | split; [exact HTA | split]].
    + intros x Hx. exact (proj1 (Hbody x Hx)).
    + intros x Hx. exact (IsTy_of_mem_typeU (proj2 (Hbody x Hx))).
  - simpl. apply IsTy_typeU.
  - simpl. apply piV_mem_typeU; [exact HmemA |].
    intros x Hx. exact (proj2 (Hbody x Hx)).
Qed.

Theorem Infer_lam_sound : forall {Gamma : list Expr} {A b s bt : Expr} {u : Level},
  InferSem m phi Gamma A s ->
  RedSem m phi Gamma s (ESort u) ->
  InferSem m phi (A :: Gamma) b bt ->
  InferSem m phi Gamma (ELam A b) (EForall A bt).
Proof.
  intros Gamma A b s bt u HA Hu Hb rho Hsat.
  destruct (mem_typeU_of HA Hu Hsat) as [HwA HmemA].
  pose proof (IsTy_of_mem_typeU HmemA) as HTA.
  assert (Hbody : forall x, x ∈ˢ interp (em_cval m) env phi rho A ->
    WellDenoted (em_cval m) env phi (push x rho) b /\
    WellDenoted (em_cval m) env phi (push x rho) bt /\
    IsTy (interp (em_cval m) env phi (push x rho) bt) /\
    interp (em_cval m) env phi (push x rho) b ∈ˢ interp (em_cval m) env phi (push x rho) bt).
  { intros x Hx. apply Hb. apply Sat_cons. exact (conj Hsat (conj HwA (conj HTA Hx))). }
  split; [| split; [| split]].
  - simpl. split; [exact HwA | split; [exact HTA | split]].
    + intros x Hx. exact (proj1 (Hbody x Hx)).
    + exists (fun x => interp (em_cval m) env phi (push x rho) bt).
      split; intros x Hx.
      * exact (proj2 (proj2 (proj2 (Hbody x Hx)))).
      * exact (proj1 (proj2 (proj2 (Hbody x Hx)))).
  - simpl. split; [exact HwA | split; [exact HTA | split]].
    + intros x Hx. exact (proj1 (proj2 (Hbody x Hx))).
    + intros x Hx. exact (proj1 (proj2 (proj2 (Hbody x Hx)))).
  - simpl. apply IsTy_piV.
  - simpl. apply lamV_mem.
    + intros x Hx. exact (proj2 (proj2 (proj2 (Hbody x Hx)))).
    + intros x Hx. exact (proj1 (proj2 (proj2 (Hbody x Hx)))).
Qed.

Theorem Infer_app_sound : forall {Gamma : list Expr} {f a tf A B ta : Expr},
  InferSem m phi Gamma f tf ->
  RedSem m phi Gamma tf (EForall A B) ->
  InferSem m phi Gamma a ta ->
  DefEqSem m phi Gamma ta A ->
  InferSem m phi Gamma (EApp f a) (inst0 B a).
Proof.
  intros Gamma f a tf A B ta Hf Hr Ha Hd rho Hsat.
  destruct (Hf rho Hsat) as [Hwf [Hwtf [HTtf Hmemf]]].
  destruct (Hr rho Hsat Hwtf (IsTy_ne_pt HTtf)) as [Hwpi Heqpi].
  rewrite Heqpi in Hmemf. simpl in Hmemf.
  simpl in Hwpi. destruct Hwpi as [HwA [HTA [HwB Hfib]]].
  destruct (Ha rho Hsat) as [Hwa [Hwta [HTta Hmema]]].
  pose proof (Hd rho Hsat Hwta HwA (IsTy_ne_pt HTta) (IsTy_ne_pt HTA)) as Heqta.
  rewrite Heqta in Hmema.
  split; [| split; [| split]].
  - simpl. split; [exact Hwf | split; [exact Hwa |]].
    destruct (classic_em (isPropFibres (interp (em_cval m) env phi rho A)
                                       (fun x => interp (em_cval m) env phi (push x rho) B))) as [Hp | Hnp].
    + exists true, (interp (em_cval m) env phi rho A),
             (fun x => interp (em_cval m) env phi (push x rho) B).
      rewrite (piV_true Hp) in Hmemf.
      split; [exact Hmemf | split; [exact Hmema | split; [intros _; exact Hp | discriminate]]].
    + exists false, (interp (em_cval m) env phi rho A),
             (fun x => interp (em_cval m) env phi (push x rho) B).
      rewrite (piV_false Hnp) in Hmemf.
      split; [exact Hmemf | split; [exact Hmema | split; [discriminate | intros _; exact HTA]]].
  - apply (@WellDenoted_inst0 _ _ (em_cval m) env phi B a rho Hwa).
    exact (HwB _ Hmema).
  - rewrite interp_inst0. exact (Hfib _ Hmema).
  - simpl. rewrite interp_inst0.
    exact (app_mem_piV Hmemf Hmema).
Qed.

Theorem Infer_letE_sound : forall {Gamma : list Expr} {T v b s tv B : Expr} {u : Level},
  InferSem m phi Gamma T s ->
  RedSem m phi Gamma s (ESort u) ->
  InferSem m phi Gamma v tv ->
  DefEqSem m phi Gamma tv T ->
  InferSem m phi Gamma (inst0 b v) B ->
  InferSem m phi Gamma (ELet T v b) B.
Proof.
  intros Gamma T v b s tv B u _ _ Hv _ Hb rho Hsat.
  destruct (Hv rho Hsat) as [Hwv _].
  destruct (Hb rho Hsat) as [Hwb [HwB [HTB Hmem]]].
  split; [| exact (conj HwB (conj HTB (eq_ind_r (fun x => x ∈ˢ _) Hmem (interp_zeta (em_cval m) env phi T v b rho))))].
  simpl. split; [exact Hwv |].
  apply (@WellDenoted_inst0 _ _ (em_cval m) env phi b v rho Hwv).
  exact Hwb.
Qed.

Theorem DefEq_eta_sound : forall {Gamma : list Expr} {A1 b1 b tb A2 B t1 : Expr},
  InferSem m phi Gamma b tb ->
  RedSem m phi Gamma tb (EForall A2 B) ->
  DefEqSem m phi Gamma A2 A1 ->
  DefEqSem m phi (A1 :: Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
  InferSem m phi (A1 :: Gamma) b1 t1 ->
  DefEqSem m phi (A1 :: Gamma) t1 B ->
  DefEqSem m phi Gamma (ELam A1 b1) b.
Proof.
  intros Gamma A1 b1 b tb A2 B t1 Htb Hr HA Hbody Ht1 HtB rho Hsat Hlam Hwb _ Hnb.
  destruct (Htb rho Hsat) as [_ [Hwtb [HTtb Hmemb]]].
  destruct (Hr rho Hsat Hwtb (IsTy_ne_pt HTtb)) as [Hwpi Heqpi].
  rewrite Heqpi in Hmemb. simpl in Hmemb.
  simpl in Hwpi. destruct Hwpi as [HwA2 [HTA2 [HwB HTB]]].
  simpl in Hlam. destruct Hlam as [HwA1 [HTA1 _]].
  pose proof (HA rho Hsat HwA2 HwA1 (IsTy_ne_pt HTA2) (IsTy_ne_pt HTA1)) as HeqA.
  assert (Hpt : forall x, x ∈ˢ interp (em_cval m) env phi rho A1 ->
    interp (em_cval m) env phi (push x rho) b1 = app (interp (em_cval m) env phi rho b) x).
  { intros x Hx.
    assert (Hx2 : x ∈ˢ interp (em_cval m) env phi rho A2) by (rewrite HeqA; exact Hx).
    assert (Hsat' : Sat (em_cval m) env phi (A1 :: Gamma) (push x rho)).
    { apply Sat_cons. exact (conj Hsat (conj HwA1 (conj HTA1 Hx))). }
    assert (Happ : WellDenoted (em_cval m) env phi (push x rho) (EApp (liftN 1 0 b) (EBVar 0))).
    { simpl. split; [apply WellDenoted_liftN_zero_push; exact Hwb | split; [exact I |]].
      rewrite interp_liftN_zero_push.
      destruct (classic_em (isPropFibres (interp (em_cval m) env phi rho A2)
                                         (fun y => interp (em_cval m) env phi (push y rho) B))) as [Hp | Hnp].
      - exists true, (interp (em_cval m) env phi rho A2),
               (fun y => interp (em_cval m) env phi (push y rho) B).
        pose proof Hmemb as Hmemb'. rewrite (piV_true Hp) in Hmemb'.
        split; [exact Hmemb' | split; [exact Hx2 | split; [intros _; exact Hp | discriminate]]].
      - exists false, (interp (em_cval m) env phi rho A2),
               (fun y => interp (em_cval m) env phi (push y rho) B).
        pose proof Hmemb as Hmemb'. rewrite (piV_false Hnp) in Hmemb'.
        split; [exact Hmemb' | split; [exact Hx2 | split; [discriminate | intros _; exact HTA2]]]. }
    destruct (Ht1 (push x rho) Hsat') as [Hwb1 [Hwt1 [HTt1 Hm1]]].
    pose proof (HtB (push x rho) Hsat' Hwt1 (HwB x Hx2) (IsTy_ne_pt HTt1) (IsTy_ne_pt (HTB x Hx2))) as HeqtB.
    rewrite HeqtB in Hm1.
    assert (Hm2 : interp (em_cval m) env phi (push x rho) (EApp (liftN 1 0 b) (EBVar 0)) ∈ˢ
                  interp (em_cval m) env phi (push x rho) B).
    { simpl. rewrite interp_liftN_zero_push. exact (app_mem_piV Hmemb Hx2). }
    pose proof (IsTy_eq_of_ne_pt (HTB x Hx2) Hm1 Hm2 (Hbody (push x rho) Hsat' Hwb1 Happ)) as Heqb1.
    simpl in Heqb1. rewrite interp_liftN_zero_push in Heqb1. exact Heqb1. }
  simpl. rewrite (lamV_congr Hpt), <- HeqA.
  exact (lamV_eta Hmemb HTB).
Qed.

Theorem DefEq_lamProp_sound : forall {Gamma : list Expr} {A1 b1 A2 b2 s : Expr} {u : Level},
  DefEqSem m phi Gamma A1 A2 ->
  DefEqSem m phi (A2 :: Gamma) b1 b2 ->
  InferSem m phi Gamma A2 s ->
  RedSem m phi Gamma s (ESort u) ->
  Level_isEquiv u LZero = true ->
  DefEqSem m phi Gamma (ELam A1 b1) (ELam A2 b2).
Proof.
  intros Gamma A1 b1 A2 b2 s u HA Hb Hs Hu Hu0 rho Hsat
    [HwA1 [HTA1 [Hwb1 _]]] [HwA2 [HTA2 [Hwb2 _]]] Hn1 Hn2.
  destruct (mem_typeU_of Hs Hu Hsat) as [_ HmemT].
  pose proof (Level_isEquiv_sound u LZero phi Hu0) as Hequ0.
  rewrite Hequ0 in HmemT. simpl in HmemT.
  pose proof (HA rho Hsat HwA1 HwA2 (IsTy_ne_pt HTA1) (IsTy_ne_pt HTA2)) as HeqA.
  simpl in Hn1, Hn2 |- *.
  rewrite HeqA in Hn1 |- *.
  apply lamV_congr. intros x Hx.
  assert (Hone : forall F : V -> V,
    lamV (interp (em_cval m) env phi rho A2) F <> pt -> F x <> pt).
  { intros F HF.
    destruct (exists_ne_pt_of_lamV HF) as [y [Hy HFy]].
    pose proof (eq_pt_of_mem_univ_zero HmemT Hy) as Hypt.
    pose proof (eq_pt_of_mem_univ_zero HmemT Hx) as Hxpt.
    subst y x. exact HFy. }
  assert (Hx1 : x ∈ˢ interp (em_cval m) env phi rho A1) by (rewrite HeqA; exact Hx).
  assert (Hsat' : Sat (em_cval m) env phi (A2 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA2 (conj HTA2 Hx))). }
  exact (Hb (push x rho) Hsat' (Hwb1 x Hx1) (Hwb2 x Hx) (Hone _ Hn1) (Hone _ Hn2)).
Qed.

Theorem DefEq_lamConst_sound : forall {Gamma : list Expr} {A1 b1 A2 b2 : Expr},
  DefEqSem m phi Gamma A1 A2 ->
  DefEqSem m phi (A2 :: Gamma) b1 b2 ->
  usesVar 0 b1 = false ->
  usesVar 0 b2 = false ->
  DefEqSem m phi Gamma (ELam A1 b1) (ELam A2 b2).
Proof.
  intros Gamma A1 b1 A2 b2 HA Hb Hc1 Hc2 rho Hsat
    [HwA1 [HTA1 [Hwb1 _]]] [HwA2 [HTA2 [Hwb2 _]]] Hn1 Hn2.
  pose proof (HA rho Hsat HwA1 HwA2 (IsTy_ne_pt HTA1) (IsTy_ne_pt HTA2)) as HeqA.
  simpl in Hn1, Hn2 |- *.
  rewrite HeqA in Hn1 |- *.
  destruct (exists_ne_pt_of_lamV Hn1) as [x1 [Hx1 HF1]].
  destruct (exists_ne_pt_of_lamV Hn2) as [x2 [_ HF2]].
  apply lamV_congr. intros x _.
  rewrite (interp_usesVar_zero (em_cval m) env phi b1 x x1 rho Hc1),
          (interp_usesVar_zero (em_cval m) env phi b2 x x1 rho Hc2).
  assert (Hx1' : x1 ∈ˢ interp (em_cval m) env phi rho A1) by (rewrite HeqA; exact Hx1).
  assert (Hsat' : Sat (em_cval m) env phi (A2 :: Gamma) (push x1 rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA2 (conj HTA2 Hx1))). }
  apply (Hb (push x1 rho) Hsat' (Hwb1 x1 Hx1') (Hwb2 x1 Hx1) HF1).
  rewrite (interp_usesVar_zero (em_cval m) env phi b2 x1 x2 rho Hc2).
  exact HF2.
Qed.

Theorem DefEq_etaProp_sound : forall {Gamma : list Expr} {A1 b1 b tb A2 B s : Expr} {u : Level},
  InferSem m phi Gamma b tb ->
  RedSem m phi Gamma tb (EForall A2 B) ->
  DefEqSem m phi Gamma A2 A1 ->
  DefEqSem m phi (A1 :: Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
  InferSem m phi Gamma A1 s ->
  RedSem m phi Gamma s (ESort u) ->
  Level_isEquiv u LZero = true ->
  DefEqSem m phi Gamma (ELam A1 b1) b.
Proof.
  intros Gamma A1 b1 b tb A2 B s u Htb Hr HA Hbody Hs Hu Hu0 rho Hsat
    [HwA1 [HTA1 [Hwb1 _]]] Hwb Hn1 Hn2.
  destruct (mem_typeU_of Hs Hu Hsat) as [_ HmemT].
  pose proof (Level_isEquiv_sound u LZero phi Hu0) as Hequ0.
  rewrite Hequ0 in HmemT. simpl in HmemT.
  destruct (Htb rho Hsat) as [_ [Hwtb [HTtb Hmemb]]].
  destruct (Hr rho Hsat Hwtb (IsTy_ne_pt HTtb)) as [Hwpi Heqpi].
  rewrite Heqpi in Hmemb. simpl in Hmemb.
  simpl in Hwpi. destruct Hwpi as [HwA2 [HTA2 [HwB HTB]]].
  pose proof (HA rho Hsat HwA2 HwA1 (IsTy_ne_pt HTA2) (IsTy_ne_pt HTA1)) as HeqA.
  assert (Hone : forall (F : V -> V) (x : V),
    x ∈ˢ interp (em_cval m) env phi rho A1 ->
    lamV (interp (em_cval m) env phi rho A1) F <> pt -> F x <> pt).
  { intros F x Hx HF.
    destruct (exists_ne_pt_of_lamV HF) as [y [Hy HFy]].
    pose proof (eq_pt_of_mem_univ_zero HmemT Hy) as Hypt.
    pose proof (eq_pt_of_mem_univ_zero HmemT Hx) as Hxpt.
    subst y x. exact HFy. }
  pose proof (lamV_eta Hmemb HTB) as Heta.
  rewrite HeqA in Heta, Hmemb.
  simpl in Hn1 |- *.
  rewrite <- Heta.
  apply lamV_congr. intros x Hx.
  assert (Hx2 : x ∈ˢ interp (em_cval m) env phi rho A2) by (rewrite HeqA; exact Hx).
  assert (Hsat' : Sat (em_cval m) env phi (A1 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA1 (conj HTA1 Hx))). }
  assert (Happ : WellDenoted (em_cval m) env phi (push x rho) (EApp (liftN 1 0 b) (EBVar 0))).
  { simpl. split; [apply WellDenoted_liftN_zero_push; exact Hwb | split; [exact I |]].
    rewrite interp_liftN_zero_push.
    destruct (classic_em (isPropFibres (interp (em_cval m) env phi rho A1)
                                       (fun y => interp (em_cval m) env phi (push y rho) B))) as [Hp | Hnp].
    - exists true, (interp (em_cval m) env phi rho A1),
             (fun y => interp (em_cval m) env phi (push y rho) B).
      pose proof Hmemb as Hmemb'. rewrite (piV_true Hp) in Hmemb'.
      split; [exact Hmemb' | split; [exact Hx | split; [intros _; exact Hp | discriminate]]].
    - exists false, (interp (em_cval m) env phi rho A1),
             (fun y => interp (em_cval m) env phi (push y rho) B).
      pose proof Hmemb as Hmemb'. rewrite (piV_false Hnp) in Hmemb'.
      split; [exact Hmemb' | split; [exact Hx | split; [discriminate | intros _; exact HTA1]]]. }
  assert (Hnb_app : app (interp (em_cval m) env phi rho b) x <> pt).
  { apply (Hone (fun y => app (interp (em_cval m) env phi rho b) y) x Hx).
    rewrite Heta. exact Hn2. }
  pose proof (Hbody (push x rho) Hsat' (Hwb1 x Hx) Happ (Hone _ x Hx Hn1)) as Heqb1.
  simpl in Heqb1. rewrite interp_liftN_zero_push in Heqb1.
  exact (Heqb1 Hnb_app).
Qed.

Theorem DefEq_appIn_sound : forall {Gamma : list Expr} {f1 a1 f2 a2 tf S B : Expr},
  DefEqSem m phi Gamma f1 f2 ->
  InferSem m phi Gamma f1 tf ->
  RedSem m phi Gamma tf (EForall S B) ->
  DefEqInSem m phi Gamma S a1 a2 ->
  DefEqSem m phi Gamma (EApp f1 a1) (EApp f2 a2).
Proof.
  intros Gamma f1 a1 f2 a2 tf S B Hf HI Hr Ha rho Hsat Hw1 Hw2 Hn1 Hn2.
  destruct (app_slot Hw1 Hn1) as [A1' [B1' [Hs1 [Hm1 _]]]].
  destruct (app_slot Hw2 Hn2) as [A2' [B2' [Hs2 [Hm2 _]]]].
  destruct Hw1 as [Hwf1 [Hwa1 _]].
  destruct Hw2 as [Hwf2 [Hwa2 _]].
  pose proof (Hf rho Hsat Hwf1 Hwf2 (fn_ne_pt Hn1) (fn_ne_pt Hn2)) as HeqF.
  destruct (HI rho Hsat) as [_ [Hwtf [HTtf Hmf]]].
  destruct (Hr rho Hsat Hwtf (IsTy_ne_pt HTtf)) as [Hwpi Heqtf].
  rewrite Heqtf in Hmf. simpl in Hmf.
  pose proof (mem_piSet_of_mem_piV Hmf (fn_ne_pt Hn1)) as HfS.
  pose proof (piSet_dom_unique Hs1 HfS) as HA1.
  rewrite <- HeqF in Hs2.
  pose proof (piSet_dom_unique Hs2 HfS) as HA2.
  simpl in Hwpi. destruct Hwpi as [HwS [HTS _]].
  rewrite HA1 in Hm1. rewrite HA2 in Hm2.
  pose proof (Ha rho Hsat HwS HTS Hwa1 Hwa2 Hm1 Hm2) as HeqA.
  simpl. rewrite HeqF, HeqA. reflexivity.
Qed.

Theorem DefEq_proofIrrel_sound : forall {Gamma : list Expr} {a ta tta : Expr} (b : Expr) {u : Level},
  InferSem m phi Gamma a ta ->
  InferSem m phi Gamma ta tta ->
  RedSem m phi Gamma tta (ESort u) ->
  Level_isEquiv u LZero = true ->
  DefEqSem m phi Gamma a b.
Proof.
  intros Gamma a ta tta b u Hta Htta Hu Hu0 rho Hsat _ _ Hna _.
  destruct (mem_typeU_of Htta Hu Hsat) as [_ HmemT].
  destruct (Hta rho Hsat) as [_ [_ [_ Hmem]]].
  pose proof (Level_isEquiv_sound u LZero phi Hu0) as Hequ0.
  rewrite Hequ0 in HmemT. simpl in HmemT.
  exfalso. apply Hna. exact (eq_pt_of_mem_univ_zero HmemT Hmem).
Qed.

Theorem DefEqIn_of_sound : forall {Gamma : list Expr} (T : Expr) {a b : Expr},
  DefEqSem m phi Gamma a b ->
  DefEqInSem m phi Gamma T a b.
Proof.
  intros Gamma T a b H rho Hsat _ HT Hwa Hwb Hma Hmb.
  apply (IsTy_eq_of_ne_pt HT Hma Hmb).
  exact (H rho Hsat Hwa Hwb).
Qed.

Theorem DefEqIn_symm_sound : forall {Gamma : list Expr} {T a b : Expr},
  DefEqInSem m phi Gamma T a b ->
  DefEqInSem m phi Gamma T b a.
Proof.
  intros Gamma T a b H rho Hsat HwT HT Hwb Hwa Hmb Hma.
  symmetry. exact (H rho Hsat HwT HT Hwa Hwb Hma Hmb).
Qed.

Theorem lam_in_piV : forall {rho : nat -> V} {A b : Expr} {D : V} {E : V -> V},
  WellDenoted (em_cval m) env phi rho (ELam A b) ->
  interp (em_cval m) env phi rho (ELam A b) ∈ˢ piV D E ->
  interp (em_cval m) env phi rho (ELam A b) <> pt ->
  interp (em_cval m) env phi rho A = D /\
  interp (em_cval m) env phi rho (ELam A b) ∈ˢ piSet D E.
Proof.
  intros rho A b D E [_ [_ [_ [B [Hfib _]]]]] Hm Hn.
  pose proof (mem_piSet_of_mem_piV Hm Hn) as HS.
  split; [| exact HS].
  simpl in Hn, HS.
  rewrite (lamV_eq_graph Hn) in HS.
  exact (piSet_dom_unique (graph_mem_piSet Hfib) HS).
Qed.

Theorem DefEqIn_lam_sound : forall {Gamma : list Expr} {T D E : Expr} (A1 : Expr) {b1 A2 b2 : Expr},
  RedSem m phi Gamma T (EForall D E) ->
  DefEqInSem m phi (A2 :: Gamma) E b1 b2 ->
  DefEqInSem m phi Gamma T (ELam A1 b1) (ELam A2 b2).
Proof.
  intros Gamma T D E A1 b1 A2 b2 Hr Hb rho Hsat HwT HT H1 H2 Hm1 Hm2.
  apply (IsTy_eq_of_ne_pt HT Hm1 Hm2). intros Hn1 Hn2.
  destruct (Hr rho Hsat HwT (IsTy_ne_pt HT)) as [Hwpi HeqT].
  rewrite HeqT in Hm1, Hm2. simpl in Hm1, Hm2.
  simpl in Hwpi. destruct Hwpi as [HwD [HTD [HwE HTE]]].
  destruct (lam_in_piV H1 Hm1 Hn1) as [HD1 HS1].
  destruct (lam_in_piV H2 Hm2 Hn2) as [HD2 HS2].
  simpl in H1, H2.
  destruct H1 as [HwA1 [HTA1 [Hwb1 _]]].
  destruct H2 as [HwA2 [HTA2 [Hwb2 _]]].
  simpl in Hn1, Hn2 |- *.
  rewrite HD1, HD2.
  apply lamV_congr. intros x Hx.
  assert (Hx1 : x ∈ˢ interp (em_cval m) env phi rho A1) by (rewrite HD1; exact Hx).
  assert (Hx2 : x ∈ˢ interp (em_cval m) env phi rho A2) by (rewrite HD2; exact Hx).
  assert (Hsat' : Sat (em_cval m) env phi (A2 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA2 (conj HTA2 Hx2))). }
  apply (Hb (push x rho) Hsat' (HwE x Hx) (HTE x Hx) (Hwb1 x Hx1) (Hwb2 x Hx2)).
  - simpl in HS1. rewrite (lamV_eq_graph Hn1), HD1 in HS1.
    rewrite <- (app_graph (F := fun y => interp (em_cval m) env phi (push y rho) b1) Hx).
    exact (app_mem_piSet HS1 Hx).
  - simpl in HS2. rewrite (lamV_eq_graph Hn2), HD2 in HS2.
    rewrite <- (app_graph (F := fun y => interp (em_cval m) env phi (push y rho) b2) Hx).
    exact (app_mem_piSet HS2 Hx).
Qed.

Theorem DefEqIn_eta_sound : forall {Gamma : list Expr} {T D E A1 b1 b : Expr},
  RedSem m phi Gamma T (EForall D E) ->
  DefEqInSem m phi (A1 :: Gamma) E b1 (EApp (liftN 1 0 b) (EBVar 0)) ->
  DefEqInSem m phi Gamma T (ELam A1 b1) b.
Proof.
  intros Gamma T D E A1 b1 b Hr Hb rho Hsat HwT HT H1 Hwb Hm1 Hmb.
  apply (IsTy_eq_of_ne_pt HT Hm1 Hmb). intros Hn1 _.
  destruct (Hr rho Hsat HwT (IsTy_ne_pt HT)) as [Hwpi HeqT].
  rewrite HeqT in Hm1, Hmb. simpl in Hm1, Hmb.
  simpl in Hwpi. destruct Hwpi as [HwD [HTD [HwE HTE]]].
  destruct (lam_in_piV H1 Hm1 Hn1) as [HD1 HS1].
  simpl in H1. destruct H1 as [HwA1 [HTA1 [Hwb1 _]]].
  pose proof Hn1 as Hn1'. simpl in Hn1' |- *.
  rewrite HD1, <- (lamV_eta Hmb HTE).
  apply lamV_congr. intros x Hx.
  assert (Hx1 : x ∈ˢ interp (em_cval m) env phi rho A1) by (rewrite HD1; exact Hx).
  assert (Hsat' : Sat (em_cval m) env phi (A1 :: Gamma) (push x rho)).
  { apply Sat_cons. exact (conj Hsat (conj HwA1 (conj HTA1 Hx1))). }
  assert (Happ : WellDenoted (em_cval m) env phi (push x rho) (EApp (liftN 1 0 b) (EBVar 0))).
  { simpl. split; [apply WellDenoted_liftN_zero_push; exact Hwb | split; [exact I |]].
    rewrite interp_liftN_zero_push.
    destruct (classic_em (isPropFibres (interp (em_cval m) env phi rho D)
                                       (fun y => interp (em_cval m) env phi (push y rho) E))) as [Hp | Hnp].
    - exists true, (interp (em_cval m) env phi rho D),
             (fun y => interp (em_cval m) env phi (push y rho) E).
      pose proof Hmb as Hmb'. rewrite (piV_true Hp) in Hmb'.
      split; [exact Hmb' | split; [exact Hx | split; [intros _; exact Hp | discriminate]]].
    - exists false, (interp (em_cval m) env phi rho D),
             (fun y => interp (em_cval m) env phi (push y rho) E).
      pose proof Hmb as Hmb'. rewrite (piV_false Hnp) in Hmb'.
      split; [exact Hmb' | split; [exact Hx | split; [discriminate | intros _; exact HTD]]]. }
  pose proof (Hb (push x rho) Hsat' (HwE x Hx) (HTE x Hx) (Hwb1 x Hx1) Happ) as Heqb1.
  simpl in Heqb1. rewrite interp_liftN_zero_push in Heqb1.
  apply Heqb1.
  - simpl in HS1. rewrite (lamV_eq_graph Hn1'), HD1 in HS1.
    rewrite <- (app_graph (F := fun y => interp (em_cval m) env phi (push y rho) b1) Hx).
    exact (app_mem_piSet HS1 Hx).
  - exact (app_mem_piV Hmb Hx).
Qed.

Theorem Red_iota_sound : forall {Gamma : list Expr} {c : Name} {ls : list Level}
    {cv : ConstantVal} {majorIdx rulePrefix : nat} {rl : RecRule} {rules : list RecRule}
    {arg reduct : Expr},
  Env_find env c = Some (CIRec cv majorIdx rulePrefix (rl :: rules)) ->
  length ls = length (cv_lparams cv) ->
  RedSem m phi Gamma (EApp (instL (cv_lparams cv) ls (rr_rhs rl)) arg) reduct ->
  RedSem m phi Gamma (EApp (EConst c ls) arg) reduct.
Proof.
  intros Gamma c ls cv majorIdx rulePrefix rl rules arg reduct Hfind Hlen Hred.
  eapply Red_trans_sound; [| exact Hred].
  apply Red_appFn_sound.
  exact (Red_delta_sound Gamma Hfind eq_refl Hlen).
Qed.

Theorem Red_appSpine_sound : forall (args : list Expr) {Gamma : list Expr} {f f' : Expr},
  RedSem m phi Gamma f f' ->
  RedSem m phi Gamma (mkAppN f args) (mkAppN f' args).
Proof.
  induction args as [| a rest IH]; intros Gamma f f' Hf; simpl.
  - exact Hf.
  - apply IH. apply Red_appFn_sound. exact Hf.
Qed.

Theorem Red_iotaSpine_sound : forall {Gamma : list Expr} {c : Name} {ls : list Level}
    {cv : ConstantVal} {majorIdx rulePrefix : nat} {rl : RecRule} {rules : list RecRule}
    {args : list Expr} {reduct : Expr},
  Env_find env c = Some (CIRec cv majorIdx rulePrefix (rl :: rules)) ->
  length ls = length (cv_lparams cv) ->
  RedSem m phi Gamma (mkAppN (instL (cv_lparams cv) ls (rr_rhs rl)) args) reduct ->
  RedSem m phi Gamma (mkAppN (EConst c ls) args) reduct.
Proof.
  intros Gamma c ls cv majorIdx rulePrefix rl rules args reduct Hfind Hlen Hred.
  eapply Red_trans_sound; [| exact Hred].
  apply Red_appSpine_sound.
  exact (Red_delta_sound Gamma Hfind eq_refl Hlen).
Qed.

Theorem Red_quotLift_sound : forall {Gamma : list Expr} {ls : list Level}
    {ci : ConstantInfo} {v arg reduct : Expr},
  Env_find env quotLiftName = Some ci ->
  const_value ci = Some v ->
  length ls = length (cv_lparams (toConstantVal ci)) ->
  RedSem m phi Gamma (EApp (instL (cv_lparams (toConstantVal ci)) ls v) arg) reduct ->
  RedSem m phi Gamma (EApp (EConst quotLiftName ls) arg) reduct.
Proof.
  intros Gamma ls ci v arg reduct Hfind Hval Hlen Hred.
  eapply Red_trans_sound; [| exact Hred].
  apply Red_appFn_sound.
  exact (Red_delta_sound Gamma Hfind Hval Hlen).
Qed.

Theorem Red_quotLiftSpine_sound : forall {Gamma : list Expr} {ls : list Level}
    {ci : ConstantInfo} {v : Expr} {args : list Expr} {reduct : Expr},
  Env_find env quotLiftName = Some ci ->
  const_value ci = Some v ->
  length ls = length (cv_lparams (toConstantVal ci)) ->
  RedSem m phi Gamma (mkAppN (instL (cv_lparams (toConstantVal ci)) ls v) args) reduct ->
  RedSem m phi Gamma (mkAppN (EConst quotLiftName ls) args) reduct.
Proof.
  intros Gamma ls ci v args reduct Hfind Hval Hlen Hred.
  eapply Red_trans_sound; [| exact Hred].
  apply Red_appSpine_sound.
  exact (Red_delta_sound Gamma Hfind Hval Hlen).
Qed.

Theorem Red_natLit_sound : forall {Gamma : list Expr} {n : nat} {T : Expr},
  InferSem m phi Gamma (natLitToConstructor n) T ->
  RedSem m phi Gamma (ELit (LitNat n)) (natLitToConstructor n).
Proof.
  intros Gamma n T Hinf rho Hsat Hw _.
  destruct (Hinf rho Hsat) as [Hw_ctor _].
  split; [exact Hw_ctor |].
  simpl in Hw |- *.
  exact (Denotes_functional
           (@Denotes_natLit_of_wf _ _ (em_cval m) env phi rho n Hw)
           (@Denotes_of_WellDenoted _ _ (em_cval m) env phi (natLitToConstructor n) rho Hw_ctor)).
Qed.

Theorem Red_strLit_sound : forall {Gamma : list Expr} {s : list nat} {T : Expr},
  InferSem m phi Gamma (strLitToConstructor s) T ->
  RedSem m phi Gamma (ELit (LitStr s)) (strLitToConstructor s).
Proof.
  intros Gamma s T Hinf rho Hsat Hw _.
  destruct (Hinf rho Hsat) as [Hw_ctor _].
  split; [exact Hw_ctor |].
  simpl in Hw |- *.
  exact (Denotes_functional
           (@Denotes_strLit_of_wf _ _ (em_cval m) env phi rho s Hw)
           (@Denotes_of_WellDenoted _ _ (em_cval m) env phi (strLitToConstructor s) rho Hw_ctor)).
Qed.

Theorem Infer_litNat_sound : forall {Gamma : list Expr} {n : nat} {T : Expr},
  natLit_wf env ->
  InferSem m phi Gamma (natLitToConstructor n) T ->
  InferSem m phi Gamma (ELit (LitNat n)) T.
Proof.
  intros Gamma n T Hwf Hinf rho Hsat.
  destruct (Hinf rho Hsat) as [Hw_ctor [HwT [HTT Hmem]]].
  split; [exact Hwf | split; [exact HwT | split; [exact HTT |]]].
  simpl.
  rewrite (Denotes_functional
             (@Denotes_natLit_of_wf _ _ (em_cval m) env phi rho n Hwf)
             (@Denotes_of_WellDenoted _ _ (em_cval m) env phi (natLitToConstructor n) rho Hw_ctor)).
  exact Hmem.
Qed.

Theorem Infer_litStr_sound : forall {Gamma : list Expr} {s : list nat} {T : Expr},
  strLit_wf env ->
  InferSem m phi Gamma (strLitToConstructor s) T ->
  InferSem m phi Gamma (ELit (LitStr s)) T.
Proof.
  intros Gamma s T Hwf Hinf rho Hsat.
  destruct (Hinf rho Hsat) as [Hw_ctor [HwT [HTT Hmem]]].
  split; [exact Hwf | split; [exact HwT | split; [exact HTT |]]].
  simpl.
  rewrite (Denotes_functional
             (@Denotes_strLit_of_wf _ _ (em_cval m) env phi rho s Hwf)
             (@Denotes_of_WellDenoted _ _ (em_cval m) env phi (strLitToConstructor s) rho Hw_ctor)).
  exact Hmem.
Qed.

(** ** 3. Mutual Soundness Theorem (`kernel_sound`, `red_sound`, `defeq_sound`, `defeqIn_sound`, `infer_sound`) *)

Theorem kernel_sound :
  (forall (Gamma : list Expr) (e e' : Expr),
    Red env Gamma e e' -> RedSem m phi Gamma e e') /\
  (forall (Gamma : list Expr) (a b : Expr),
    DefEq env Gamma a b -> DefEqSem m phi Gamma a b) /\
  (forall (Gamma : list Expr) (T a b : Expr),
    DefEqIn env Gamma T a b -> DefEqInSem m phi Gamma T a b) /\
  (forall (Gamma : list Expr) (e T : Expr),
    Infer env Gamma e T -> InferSem m phi Gamma e T).
Proof.
  apply Kernel_mutind.
  - (* Red_refl *) exact Red_refl_sound.
  - (* Red_trans *) intros Gamma e1 e2 e3 _ IH1 _ IH2. exact (Red_trans_sound IH1 IH2).
  - (* Red_appFn *) intros Gamma f f' a _ IHf. exact (Red_appFn_sound a IHf).
  - (* Red_beta *) exact Red_beta_sound.
  - (* Red_zeta *) exact Red_zeta_sound.
  - (* Red_delta *) intros Gamma c ls ci v Hfind Hval Hlen. exact (Red_delta_sound Gamma Hfind Hval Hlen).
  - (* Red_iota *) intros Gamma c ls cv majorIdx rulePrefix rl rules arg reduct Hfind Hlen _ IH.
    exact (Red_iota_sound Hfind Hlen IH).
  - (* Red_iotaSpine *) intros Gamma c ls cv majorIdx rulePrefix rl rules args reduct Hfind Hlen _ IH.
    exact (Red_iotaSpine_sound Hfind Hlen IH).
  - (* Red_quotLift *) intros Gamma ls ci v arg reduct Hfind Hval Hlen _ IH.
    exact (Red_quotLift_sound Hfind Hval Hlen IH).
  - (* Red_quotLiftSpine *) intros Gamma ls ci v args reduct Hfind Hval Hlen _ IH.
    exact (Red_quotLiftSpine_sound Hfind Hval Hlen IH).
  - (* Red_natLit *) intros Gamma n T _ IH. exact (Red_natLit_sound IH).
  - (* Red_strLit *) intros Gamma s T _ IH. exact (Red_strLit_sound IH).
  - (* DefEq_refl *) exact DefEq_refl_sound.
  - (* DefEq_symm *) intros Gamma a b _ IH. exact (DefEq_symm_sound IH).
  - (* DefEq_redL *) intros Gamma a a' b _ IHr _ IHd. exact (DefEq_redL_sound IHr IHd).
  - (* DefEq_sort *) intros Gamma u v Heq. exact (DefEq_sort_sound Gamma Heq).
  - (* DefEq_const *) intros Gamma c ls ls' Heq. exact (DefEq_const_sound Gamma c Heq).
  - (* DefEq_app *) intros Gamma f1 a1 f2 a2 _ IHf _ IHa. exact (DefEq_app_sound IHf IHa).
  - (* DefEq_appIn *) intros Gamma f1 a1 f2 a2 tf S B _ IHf _ IHI _ IHr _ IHa.
    exact (DefEq_appIn_sound IHf IHI IHr IHa).
  - (* DefEq_pi *) intros Gamma A1 B1 A2 B2 _ IHA _ IHB. exact (DefEq_pi_sound IHA IHB).
  - (* DefEq_lam *) intros Gamma A1 b1 A2 b2 t1 t2 _ IHA _ IHb _ IHt1 _ IHt2 _ IHt.
    exact (DefEq_lam_sound IHA IHb IHt1 IHt2 IHt).
  - (* DefEq_lamProp *) intros Gamma A1 b1 A2 b2 s u _ IHA _ IHb _ IHs _ IHu Hu0.
    exact (DefEq_lamProp_sound IHA IHb IHs IHu Hu0).
  - (* DefEq_lamConst *) intros Gamma A1 b1 A2 b2 _ IHA _ IHb Hc1 Hc2.
    exact (DefEq_lamConst_sound IHA IHb Hc1 Hc2).
  - (* DefEq_eta *) intros Gamma A1 b1 b tb A2 B t1 _ IHtb _ IHr _ IHA _ IHbody _ IHt1 _ IHtB.
    exact (DefEq_eta_sound IHtb IHr IHA IHbody IHt1 IHtB).
  - (* DefEq_etaProp *) intros Gamma A1 b1 b tb A2 B s u _ IHtb _ IHr _ IHA _ IHbody _ IHs _ IHu Hu0.
    exact (DefEq_etaProp_sound IHtb IHr IHA IHbody IHs IHu Hu0).
  - (* DefEq_proofIrrel *) intros Gamma a ta tta b u _ IHta _ IHtta _ IHu Hu0.
    exact (DefEq_proofIrrel_sound b IHta IHtta IHu Hu0).
  - (* DefEqIn_of *) intros Gamma T a b _ IH. exact (DefEqIn_of_sound T IH).
  - (* DefEqIn_symm *) intros Gamma T a b _ IH. exact (DefEqIn_symm_sound IH).
  - (* DefEqIn_lam *) intros Gamma T D E A1 b1 A2 b2 _ IHr _ IHb.
    exact (DefEqIn_lam_sound A1 IHr IHb).
  - (* DefEqIn_eta *) intros Gamma T D E A1 b1 b _ IHr _ IHb.
    exact (DefEqIn_eta_sound IHr IHb).
  - (* Infer_bvar *) intros Gamma i A Hnth. exact (Infer_bvar_sound Hnth).
  - (* Infer_sort *) exact Infer_sort_sound.
  - (* Infer_const *) intros Gamma c ls ci Hfind Hlen. exact (Infer_const_sound Gamma Hfind Hlen).
  - (* Infer_app *) intros Gamma f a tf A B ta _ IHf _ IHr _ IHa _ IHd.
    exact (Infer_app_sound IHf IHr IHa IHd).
  - (* Infer_lam *) intros Gamma A b s bt u _ IHA _ IHu _ IHb.
    exact (Infer_lam_sound IHA IHu IHb).
  - (* Infer_pi *) intros Gamma A B s t u v _ IHA _ IHu _ IHB _ IHv.
    exact (Infer_pi_sound IHA IHu IHB IHv).
  - (* Infer_letE *) intros Gamma T v b s tv B u _ IHT _ IHu _ IHv _ IHd _ IHb.
    exact (Infer_letE_sound IHT IHu IHv IHd IHb).
  - (* Infer_litNat *) intros Gamma n T Hwf _ IH. exact (Infer_litNat_sound Hwf IH).
  - (* Infer_litStr *) intros Gamma s T Hwf _ IH. exact (Infer_litStr_sound Hwf IH).
Qed.

Theorem red_sound : forall (Gamma : list Expr) (e e' : Expr),
  Red env Gamma e e' -> RedSem m phi Gamma e e'.
Proof. exact (proj1 kernel_sound). Qed.

Theorem defeq_sound : forall (Gamma : list Expr) (a b : Expr),
  DefEq env Gamma a b -> DefEqSem m phi Gamma a b.
Proof. exact (proj1 (proj2 kernel_sound)). Qed.

Theorem defeqIn_sound : forall (Gamma : list Expr) (T a b : Expr),
  DefEqIn env Gamma T a b -> DefEqInSem m phi Gamma T a b.
Proof. exact (proj1 (proj2 (proj2 kernel_sound))). Qed.

Theorem infer_sound : forall (Gamma : list Expr) (e T : Expr),
  Infer env Gamma e T -> InferSem m phi Gamma e T.
Proof. exact (proj2 (proj2 (proj2 kernel_sound))). Qed.

End RuleSoundness.
