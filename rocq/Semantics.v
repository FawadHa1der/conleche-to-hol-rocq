(** * Semantics.v: Set-Theoretic Interpretation, Well-Denoted Terms, and Environment Models
    Ported from:
    - whitepaper/Fragment/Interp.lean
    - whitepaper/Fragment/WellDenoted.lean
    - whitepaper/Fragment/EnvModel.lean
    - ConLeche/Model/Denotes.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.

Import ListNotations.
Set Implicit Arguments.

Section SemanticsSection.

Context {V : Type} `{ST : SetTheory V}.

(** ** 1. Variable Environment Operations (push, shiftE, instE) *)

Definition shiftE (n k : nat) (rho : nat -> V) (i : nat) : V :=
  if Nat.ltb i k then rho i else rho (i + n).

Definition instE (a : V) (k : nat) (rho : nat -> V) (i : nat) : V :=
  if Nat.ltb i k then rho i
  else if Nat.eqb i k then a
  else rho (i - 1).

Theorem push_zero : forall (x : V) (rho : nat -> V), push x rho 0 = x.
Proof. reflexivity. Qed.

Theorem push_succ : forall (x : V) (rho : nat -> V) (i : nat), push x rho (S i) = rho i.
Proof. reflexivity. Qed.

Theorem shiftE_zero : forall (rho : nat -> V) (i : nat),
  shiftE 0 0 rho i = rho i.
Proof.
  intros rho i. unfold shiftE. simpl.
  replace (i + 0) with i by lia. reflexivity.
Qed.

Theorem shiftE_zero_push : forall (x : V) (rho : nat -> V) (i : nat),
  shiftE 1 0 (push x rho) i = rho i.
Proof.
  intros x rho i. unfold shiftE. simpl.
  replace (i + 1) with (S i) by lia. reflexivity.
Qed.

Theorem shiftE_succ_push : forall (n : nat) (x : V) (rho : nat -> V) (i : nat),
  shiftE (S n) 0 (push x rho) i = shiftE n 0 rho i.
Proof.
  intros n x rho i. unfold shiftE. simpl.
  replace (i + S n) with (S (i + n)) by lia. reflexivity.
Qed.

Theorem push_shiftE : forall (x : V) (n k : nat) (rho : nat -> V) (i : nat),
  push x (shiftE n k rho) i = shiftE n (S k) (push x rho) i.
Proof.
  intros x n k rho [| i]; unfold shiftE; simpl; [reflexivity |].
  change (Nat.ltb (S i) (S k)) with (Nat.ltb i k).
  destruct (Nat.ltb i k); reflexivity.
Qed.

Theorem push_instE : forall (x a : V) (k : nat) (rho : nat -> V) (i : nat),
  push x (instE a k rho) i = instE a (S k) (push x rho) i.
Proof.
  intros x a k rho [| i]; unfold instE; simpl; [reflexivity |].
  change (Nat.ltb (S i) (S k)) with (Nat.ltb i k).
  destruct (Nat.ltb i k) eqn:E1; [reflexivity |].
  destruct (Nat.eqb i k) eqn:E2; [reflexivity |].
  apply Nat.ltb_ge in E1. apply Nat.eqb_neq in E2.
  destruct i as [| j]; [lia |].
  simpl. replace (j - 0) with j by lia. reflexivity.
Qed.

Theorem instE_zero : forall (a : V) (rho : nat -> V) (i : nat),
  instE a 0 rho i = push a rho i.
Proof.
  intros a rho [| i]; unfold instE; simpl; [reflexivity |].
  replace (i - 0) with i by lia. reflexivity.
Qed.

Theorem shiftE_add : forall (k n : nat) (rho : nat -> V) (i : nat),
  shiftE k 0 (shiftE n k rho) i = shiftE (k + n) 0 rho i.
Proof.
  intros k n rho i. unfold shiftE. simpl.
  destruct (Nat.ltb (i + k) k) eqn:E.
  - apply Nat.ltb_lt in E. lia.
  - f_equal. lia.
Qed.

(** ** 2. Term Interpretation into V *)

Fixpoint interp_natLit (cval : Name -> (Name -> nat) -> V) (phi : Name -> nat) (n : nat) : V :=
  match n with
  | 0 => cval natZeroName (Level_substFn phi [] [])
  | S k => app (cval natSuccName (Level_substFn phi [] [])) (interp_natLit cval phi k)
  end.

(** List constructor parameters are declaration-local names.  Reading the
    installed list avoids identifying extensionally equal level valuations
    by an extra function-extensionality axiom. *)
Definition literalLevelParams (env : Env) (c : Name) : list Name :=
  match Env_find env c with
  | Some ci => cv_lparams (toConstantVal ci)
  | None => []
  end.

Fixpoint interp_charList (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat) (cs : list nat) : V :=
  match cs with
  | [] =>
    app (cval listNilName (Level_substFn phi (literalLevelParams env listNilName) [LZero]))
        (cval charName (Level_substFn phi [] []))
  | c :: rest =>
    app
      (app
        (app (cval listConsName (Level_substFn phi (literalLevelParams env listConsName) [LZero]))
             (cval charName (Level_substFn phi [] [])))
        (app (cval charOfNatName (Level_substFn phi [] []))
             (interp_natLit cval phi c)))
      (interp_charList cval env phi rest)
  end.

Definition interp_strLit (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat) (s : list nat) : V :=
  app (cval stringOfListName (Level_substFn phi [] []))
      (interp_charList cval env phi s).

Fixpoint interp (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
    (rho : nat -> V) (e : Expr) : V :=
  match e with
  | EBVar i => rho i
  | EFVar _ _ => pt
  | ESort u => typeU (Level_eval phi u)
  | EConst c us =>
    match Env_find env c with
    | Some ci => cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) us)
    | None => pt
    end
  | EApp f a => app (interp cval env phi rho f) (interp cval env phi rho a)
  | ELam ty b =>
    lamV (interp cval env phi rho ty)
         (fun x => interp cval env phi (push x rho) b)
  | EForall ty b =>
    piV (interp cval env phi rho ty)
        (fun x => interp cval env phi (push x rho) b)
  | ELet _ v b =>
    interp cval env phi (push (interp cval env phi rho v) rho) b
  | ELit (LitNat n) => interp_natLit cval phi n
  | ELit (LitStr s) => interp_strLit cval env phi s
  | EProj _ i sub => field (S i) (interp cval env phi rho sub)
  end.

(** ** 3. Extensionality, Lifting, Substitution, and Level Instantiation for interp *)

Theorem interp_ext : forall cval env phi (e : Expr) {rho rho' : nat -> V},
  (forall i, rho i = rho' i) ->
  interp cval env phi rho e = interp cval env phi rho' e.
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | ty IHty b IHb | ty IHty b IHb | ty IHty v IHv b IHb | l | s i sub IHsub];
    intros rho rho' Heq; simpl; auto.
  - rewrite (IHf _ _ Heq), (IHa _ _ Heq). reflexivity.
  - rewrite (IHty _ _ Heq).
    apply lamV_congr. intros x _.
    apply IHb. intros [| j]; simpl; [reflexivity | apply Heq].
  - rewrite (IHty _ _ Heq).
    apply piV_congr. intros x _.
    apply IHb. intros [| j]; simpl; [reflexivity | apply Heq].
  - rewrite (IHv _ _ Heq).
    apply IHb. intros [| j]; simpl; [reflexivity | apply Heq].
  - rewrite (IHsub _ _ Heq). reflexivity.
Qed.

Theorem interp_liftN : forall cval env phi (e : Expr) (n k : nat) (rho : nat -> V),
  interp cval env phi rho (liftN n k e) = interp cval env phi (shiftE n k rho) e.
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | ty IHty b IHb | ty IHty b IHb | ty IHty v IHv b IHb | l | s i sub IHsub];
    intros n k rho; simpl; auto.
  - unfold shiftE. destruct (Nat.ltb i k); reflexivity.
  - rewrite IHf, IHa. reflexivity.
  - rewrite IHty. apply lamV_congr. intros x _.
    rewrite IHb. apply interp_ext. intro i. symmetry. apply push_shiftE.
  - rewrite IHty. apply piV_congr. intros x _.
    rewrite IHb. apply interp_ext. intro i. symmetry. apply push_shiftE.
  - rewrite IHv, IHb. apply interp_ext. intro i. symmetry. apply push_shiftE.
  - rewrite IHsub. reflexivity.
Qed.

Theorem interp_liftN_zero_push : forall cval env phi (e : Expr) (x : V) (rho : nat -> V),
  interp cval env phi (push x rho) (liftN 1 0 e) = interp cval env phi rho e.
Proof.
  intros cval env phi e x rho.
  rewrite interp_liftN. apply interp_ext. intro i. apply shiftE_zero_push.
Qed.

Theorem interp_inst : forall cval env phi (e a : Expr) (k : nat) (rho : nat -> V),
  interp cval env phi rho (inst e a k) =
  interp cval env phi (instE (interp cval env phi (shiftE k 0 rho) a) k rho) e.
Proof.
  intros cval env phi e a.
  induction e as [i | idx ty IHty | u | c us | f IHf b IHb | ty IHty b IHb | ty IHty b IHb | ty IHty v IHv b IHb | l | s i sub IHsub];
    intros k rho; simpl; auto.
  - unfold instE. destruct (Nat.ltb i k) eqn:E1; [reflexivity |].
    destruct (Nat.eqb i k) eqn:E2; [| reflexivity].
    apply interp_liftN.
  - rewrite IHf, IHb. reflexivity.
  - rewrite IHty. apply lamV_congr. intros x _.
    rewrite IHb. apply interp_ext. intro i.
    rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)).
    symmetry. apply push_instE.
  - rewrite IHty. apply piV_congr. intros x _.
    rewrite IHb. apply interp_ext. intro i.
    rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)).
    symmetry. apply push_instE.
  - rewrite IHv, IHb. apply interp_ext. intro i.
    rewrite (interp_ext cval env phi a (shiftE_succ_push k _ rho)).
    symmetry. apply push_instE.
  - rewrite IHsub. reflexivity.
Qed.

Theorem interp_inst0 : forall cval env phi (b a : Expr) (rho : nat -> V),
  interp cval env phi rho (inst0 b a) =
  interp cval env phi (push (interp cval env phi rho a) rho) b.
Proof.
  intros cval env phi b a rho. unfold inst0.
  rewrite interp_inst. apply interp_ext. intro i.
  rewrite (interp_ext cval env phi a (shiftE_zero rho)).
  apply instE_zero.
Qed.

Theorem interp_zeta : forall cval env phi (T v b : Expr) (rho : nat -> V),
  interp cval env phi rho (ELet T v b) = interp cval env phi rho (inst0 b v).
Proof.
  intros cval env phi T v b rho.
  symmetry. apply interp_inst0.
Qed.

(** Syntactic check whether de Bruijn variable `k` occurs in `e` *)
Fixpoint usesVar (k : nat) (e : Expr) : bool :=
  match e with
  | EBVar i => Nat.eqb i k
  | EFVar _ ty => usesVar k ty
  | ESort _ => false
  | EConst _ _ => false
  | EApp f a => usesVar k f || usesVar k a
  | ELam ty b | EForall ty b => usesVar k ty || usesVar (S k) b
  | ELet ty v b => usesVar k ty || usesVar k v || usesVar (S k) b
  | ELit _ => false
  | EProj _ _ sub => usesVar k sub
  end.

Theorem interp_usesVar : forall cval env phi (b : Expr) (k : nat) (rho1 rho2 : nat -> V),
  usesVar k b = false ->
  (forall i, i <> k -> rho1 i = rho2 i) ->
  interp cval env phi rho1 b = interp cval env phi rho2 b.
Proof.
  intros cval env phi b.
  induction b as [i | idx ty IHty | u | c us | f IHf a IHa | ty IHty body IHbody | ty IHty body IHbody | ty IHty v IHv body IHbody | l | s i sub IHsub];
    intros k rho1 rho2 Hk Hrho; simpl in *; auto.
  - apply Nat.eqb_neq in Hk. apply Hrho. exact Hk.
  - apply orb_false_iff in Hk as [H1 H2].
    rewrite (IHf k rho1 rho2 H1 Hrho), (IHa k rho1 rho2 H2 Hrho). reflexivity.
  - apply orb_false_iff in Hk as [H1 H2].
    rewrite (IHty k rho1 rho2 H1 Hrho).
    apply lamV_congr. intros z _.
    apply (IHbody (S k)); [exact H2 |].
    intros [| j] Hne; simpl; [reflexivity | apply Hrho; lia].
  - apply orb_false_iff in Hk as [H1 H2].
    rewrite (IHty k rho1 rho2 H1 Hrho).
    apply piV_congr. intros z _.
    apply (IHbody (S k)); [exact H2 |].
    intros [| j] Hne; simpl; [reflexivity | apply Hrho; lia].
  - apply orb_false_iff in Hk as [H12 H3].
    apply orb_false_iff in H12 as [H1 H2].
    rewrite (IHv k rho1 rho2 H2 Hrho).
    apply (IHbody (S k)); [exact H3 |].
    intros [| j] Hne; simpl; [reflexivity | apply Hrho; lia].
  - rewrite (IHsub k rho1 rho2 Hk Hrho). reflexivity.
Qed.

Theorem interp_usesVar_zero : forall cval env phi (b : Expr) (x y : V) (rho : nat -> V),
  usesVar 0 b = false ->
  interp cval env phi (push x rho) b = interp cval env phi (push y rho) b.
Proof.
  intros cval env phi b x y rho Hno.
  apply (@interp_usesVar cval env phi b 0 (push x rho) (push y rho) Hno).
  intros [| j] Hne; [contradiction | reflexivity].
Qed.

(** ** 4. Well-Denoted Terms and Context Satisfaction *)

Definition natLit_wf (env : Env) : Prop :=
  exists ci0 ci1,
    Env_find env natZeroName = Some ci0 /\
    cv_lparams (toConstantVal ci0) = [] /\
    Env_find env natSuccName = Some ci1 /\
    cv_lparams (toConstantVal ci1) = [].

Definition strLit_wf (env : Env) : Prop :=
  natLit_wf env /\
  exists ciNil ciCons ciChar ciOfNat ciStr,
    Env_find env listNilName = Some ciNil /\
    length (cv_lparams (toConstantVal ciNil)) = 1 /\
    Env_find env listConsName = Some ciCons /\
    length (cv_lparams (toConstantVal ciCons)) = 1 /\
    Env_find env charName = Some ciChar /\
    cv_lparams (toConstantVal ciChar) = [] /\
    Env_find env charOfNatName = Some ciOfNat /\
    cv_lparams (toConstantVal ciOfNat) = [] /\
    Env_find env stringOfListName = Some ciStr /\
    cv_lparams (toConstantVal ciStr) = [].

Fixpoint WellDenoted (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
    (rho : nat -> V) (e : Expr) : Prop :=
  match e with
  | EBVar _ => True
  | EFVar _ _ => False
  | ESort _ => True
  | EConst c us =>
    exists ci,
      Env_find env c = Some ci /\
      length us = length (cv_lparams (toConstantVal ci))
  | EApp f a =>
    WellDenoted cval env phi rho f /\
    WellDenoted cval env phi rho a /\
    exists (p : bool) (A : V) (B : V -> V),
      interp cval env phi rho f ∈ˢ piR p A B /\
      interp cval env phi rho a ∈ˢ A /\
      (p = true -> isPropFibres A B) /\
      (p = false -> IsTy A)
  | ELam A b =>
    WellDenoted cval env phi rho A /\
    IsTy (interp cval env phi rho A) /\
    (forall x, x ∈ˢ interp cval env phi rho A ->
      WellDenoted cval env phi (push x rho) b) /\
    exists B : V -> V,
      (forall x, x ∈ˢ interp cval env phi rho A ->
        interp cval env phi (push x rho) b ∈ˢ B x) /\
      (forall x, x ∈ˢ interp cval env phi rho A -> IsTy (B x))
  | EForall A B =>
    WellDenoted cval env phi rho A /\
    IsTy (interp cval env phi rho A) /\
    (forall x, x ∈ˢ interp cval env phi rho A ->
      WellDenoted cval env phi (push x rho) B) /\
    (forall x, x ∈ˢ interp cval env phi rho A ->
      IsTy (interp cval env phi (push x rho) B))
  | ELet _ v b =>
    WellDenoted cval env phi rho v /\
    WellDenoted cval env phi (push (interp cval env phi rho v) rho) b
  | ELit (LitNat _) => natLit_wf env
  | ELit (LitStr _) => strLit_wf env
  | EProj T i sub =>
    (exists entry, Env_findProj env T i = Some entry) /\
    WellDenoted cval env phi rho sub
  end.

Theorem WellDenoted_ext : forall cval env phi (e : Expr) {rho rho' : nat -> V},
  (forall i, rho i = rho' i) ->
  (WellDenoted cval env phi rho e <-> WellDenoted cval env phi rho' e).
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros rho rho' Heq; simpl; try tauto.
  - (* EApp *)
    rewrite (IHf _ _ Heq), (IHa _ _ Heq),
            (interp_ext cval env phi f Heq), (interp_ext cval env phi a Heq).
    reflexivity.
  - (* ELam *)
    assert (Heq_push : forall x, forall i, push x rho i = push x rho' i).
    { intros x [| j]; simpl; [reflexivity | apply Heq]. }
    rewrite (IHA _ _ Heq), (interp_ext cval env phi A Heq).
    split; intros [H1 [H2 [H3 [B [H4 H5]]]]];
      (split; [exact H1 | split; [exact H2 | split]]);
      [ intros x Hx; apply (IHb _ _ (Heq_push x)); exact (H3 x Hx)
      | exists B; split; [intros x Hx; rewrite <- (interp_ext cval env phi b (Heq_push x)); exact (H4 x Hx) | exact H5]
      | intros x Hx; apply (IHb _ _ (Heq_push x)); exact (H3 x Hx)
      | exists B; split; [intros x Hx; rewrite (interp_ext cval env phi b (Heq_push x)); exact (H4 x Hx) | exact H5] ].
  - (* EForall *)
    assert (Heq_push : forall x, forall i, push x rho i = push x rho' i).
    { intros x [| j]; simpl; [reflexivity | apply Heq]. }
    rewrite (IHA _ _ Heq), (interp_ext cval env phi A Heq).
    split; intros [H1 [H2 [H3 H4]]];
      (split; [exact H1 | split; [exact H2 | split]]);
      [ intros x Hx; apply (IHB _ _ (Heq_push x)); exact (H3 x Hx)
      | intros x Hx; rewrite <- (interp_ext cval env phi B (Heq_push x)); exact (H4 x Hx)
      | intros x Hx; apply (IHB _ _ (Heq_push x)); exact (H3 x Hx)
      | intros x Hx; rewrite (interp_ext cval env phi B (Heq_push x)); exact (H4 x Hx) ].
  - (* ELet *)
    assert (Heq_push : forall i,
      push (interp cval env phi rho v) rho i = push (interp cval env phi rho' v) rho' i).
    { intros [| j]; simpl; [apply (interp_ext cval env phi v Heq) | apply Heq]. }
    rewrite (IHv _ _ Heq), (IHb _ _ Heq_push). reflexivity.
  - (* EProj *)
    rewrite (IHsub _ _ Heq). reflexivity.
Qed.

Theorem WellDenoted_liftN : forall cval env phi (e : Expr) (n k : nat) (rho : nat -> V),
  WellDenoted cval env phi rho (liftN n k e) <->
  WellDenoted cval env phi (shiftE n k rho) e.
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [m | s] | T i sub IHsub];
    intros n k rho; simpl; try tauto.
  - (* EBVar *)
    destruct (Nat.ltb i k); tauto.
  - (* EApp *)
    rewrite IHf, IHa, !interp_liftN. reflexivity.
  - (* ELam *)
    rewrite IHA, !interp_liftN.
    split; intros [H1 [H2 [H3 [B [H4 H5]]]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx.
      pose proof (H3 x Hx) as H3x.
      apply IHb in H3x.
      eapply WellDenoted_ext; [| exact H3x].
      intro i. apply push_shiftE.
    + exists B. split; [| exact H5].
      intros x Hx. pose proof (H4 x Hx) as H4x.
      rewrite interp_liftN in H4x.
      rewrite (interp_ext cval env phi b (push_shiftE x n k rho)).
      exact H4x.
    + intros x Hx. apply IHb.
      eapply WellDenoted_ext; [| exact (H3 x Hx)].
      intro i. symmetry. apply push_shiftE.
    + exists B. split; [| exact H5].
      intros x Hx. rewrite interp_liftN.
      rewrite <- (interp_ext cval env phi b (push_shiftE x n k rho)).
      exact (H4 x Hx).
  - (* EForall *)
    rewrite IHA, !interp_liftN.
    split; intros [H1 [H2 [H3 H4]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx. pose proof (H3 x Hx) as H3x. apply IHB in H3x.
      eapply WellDenoted_ext; [| exact H3x].
      intro i. apply push_shiftE.
    + intros x Hx. pose proof (H4 x Hx) as H4x.
      rewrite interp_liftN in H4x.
      rewrite (interp_ext cval env phi B (push_shiftE x n k rho)).
      exact H4x.
    + intros x Hx. apply IHB.
      eapply WellDenoted_ext; [| exact (H3 x Hx)].
      intro i. symmetry. apply push_shiftE.
    + intros x Hx. rewrite interp_liftN.
      rewrite <- (interp_ext cval env phi B (push_shiftE x n k rho)).
      exact (H4 x Hx).
  - (* ELet *)
    rewrite IHv, IHb, !interp_liftN.
    split; intros [H1 H2]; (split; [exact H1 |]).
    + eapply WellDenoted_ext; [| exact H2].
      intro i. apply push_shiftE.
    + eapply WellDenoted_ext; [| exact H2].
      intro i. symmetry. apply push_shiftE.
  - (* EProj *)
    rewrite IHsub. reflexivity.
Qed.

Theorem WellDenoted_liftN_zero_push : forall cval env phi (e : Expr) (x : V) (rho : nat -> V),
  WellDenoted cval env phi (push x rho) (liftN 1 0 e) <->
  WellDenoted cval env phi rho e.
Proof.
  intros cval env phi e x rho.
  rewrite WellDenoted_liftN.
  apply WellDenoted_ext. intro i. apply shiftE_zero_push.
Qed.

Theorem WellDenoted_inst : forall cval env phi (e a : Expr) (k : nat) (rho : nat -> V),
  WellDenoted cval env phi (shiftE k 0 rho) a ->
  (WellDenoted cval env phi rho (inst e a k) <->
   WellDenoted cval env phi (instE (interp cval env phi (shiftE k 0 rho) a) k rho) e).
Proof.
  intros cval env phi e a.
  induction e as [i | idx ty IHty | u | c us | f IHf b IHb | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [m | s] | T i sub IHsub];
    intros k rho Ha; simpl; try tauto.
  - (* EBVar *)
    destruct (Nat.ltb i k); [tauto |].
    destruct (Nat.eqb i k); [| tauto].
    rewrite WellDenoted_liftN. tauto.
  - (* EApp *)
    rewrite (IHf k rho Ha), (IHb k rho Ha), !interp_inst. reflexivity.
  - (* ELam *)
    rewrite (IHA k rho Ha), !interp_inst.
    assert (Ha_succ : forall x : V, WellDenoted cval env phi (shiftE (S k) 0 (push x rho)) a).
    { intro x. eapply WellDenoted_ext; [| exact Ha].
      intro i. apply shiftE_succ_push. }
    assert (Heq_env : forall x i,
      push x (instE (interp cval env phi (shiftE k 0 rho) a) k rho) i =
      instE (interp cval env phi (shiftE (S k) 0 (push x rho)) a) (S k) (push x rho) i).
    { intros x i.
      rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)).
      apply push_instE. }
    split; intros [H1 [H2 [H3 [B [H4 H5]]]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx.
      pose proof (H3 x Hx) as H3x.
      apply (IHb (S k) (push x rho) (Ha_succ x)) in H3x.
      eapply WellDenoted_ext; [| exact H3x].
      intro i. apply Heq_env.
    + exists B. split; [| exact H5].
      intros x Hx. pose proof (H4 x Hx) as H4x.
      rewrite interp_inst in H4x.
      rewrite (interp_ext cval env phi b (Heq_env x)).
      exact H4x.
    + intros x Hx.
      apply (IHb (S k) (push x rho) (Ha_succ x)).
      eapply WellDenoted_ext; [| exact (H3 x Hx)].
      intro i. symmetry. apply Heq_env.
    + exists B. split; [| exact H5].
      intros x Hx. rewrite interp_inst.
      rewrite <- (interp_ext cval env phi b (Heq_env x)).
      exact (H4 x Hx).
  - (* EForall *)
    rewrite (IHA k rho Ha), !interp_inst.
    assert (Ha_succ : forall x : V, WellDenoted cval env phi (shiftE (S k) 0 (push x rho)) a).
    { intro x. eapply WellDenoted_ext; [| exact Ha].
      intro i. apply shiftE_succ_push. }
    assert (Heq_env : forall x i,
      push x (instE (interp cval env phi (shiftE k 0 rho) a) k rho) i =
      instE (interp cval env phi (shiftE (S k) 0 (push x rho)) a) (S k) (push x rho) i).
    { intros x i.
      rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)).
      apply push_instE. }
    split; intros [H1 [H2 [H3 H4]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx. pose proof (H3 x Hx) as H3x.
      apply (IHB (S k) (push x rho) (Ha_succ x)) in H3x.
      eapply WellDenoted_ext; [| exact H3x].
      intro i. apply Heq_env.
    + intros x Hx. pose proof (H4 x Hx) as H4x.
      rewrite interp_inst in H4x.
      rewrite (interp_ext cval env phi B (Heq_env x)).
      exact H4x.
    + intros x Hx.
      apply (IHB (S k) (push x rho) (Ha_succ x)).
      eapply WellDenoted_ext; [| exact (H3 x Hx)].
      intro i. symmetry. apply Heq_env.
    + intros x Hx. rewrite interp_inst.
      rewrite <- (interp_ext cval env phi B (Heq_env x)).
      exact (H4 x Hx).
  - (* ELet *)
    rewrite (IHv k rho Ha), !interp_inst.
    assert (Ha_succ : forall x : V, WellDenoted cval env phi (shiftE (S k) 0 (push x rho)) a).
    { intro x. eapply WellDenoted_ext; [| exact Ha].
      intro i. apply shiftE_succ_push. }
    assert (Heq_env : forall x i,
      push x (instE (interp cval env phi (shiftE k 0 rho) a) k rho) i =
      instE (interp cval env phi (shiftE (S k) 0 (push x rho)) a) (S k) (push x rho) i).
    { intros x i.
      rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)).
      apply push_instE. }
    split; intros [H1 H2]; (split; [exact H1 |]).
    + apply (IHb (S k) _ (Ha_succ _)) in H2.
      eapply WellDenoted_ext; [| exact H2].
      intro i. apply Heq_env.
    + apply (IHb (S k) _ (Ha_succ _)).
      eapply WellDenoted_ext; [| exact H2].
      intro i. symmetry. apply Heq_env.
  - (* EProj *)
    rewrite (IHsub k rho Ha). reflexivity.
Qed.

Theorem WellDenoted_inst0 : forall cval env phi (b a : Expr) (rho : nat -> V),
  WellDenoted cval env phi rho a ->
  (WellDenoted cval env phi rho (inst0 b a) <->
   WellDenoted cval env phi (push (interp cval env phi rho a) rho) b).
Proof.
  intros cval env phi b a rho Ha. unfold inst0.
  assert (Ha0 : WellDenoted cval env phi (shiftE 0 0 rho) a).
  { eapply WellDenoted_ext; [| exact Ha].
    intro i. apply shiftE_zero. }
  rewrite (@WellDenoted_inst cval env phi b a 0 rho Ha0).
  apply WellDenoted_ext. intro i.
  rewrite (interp_ext cval env phi a (shiftE_zero rho)).
  apply instE_zero.
Qed.

(** ** 5. Context Satisfaction (Sat) *)

Fixpoint Sat (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
    (Gamma : list Expr) (rho : nat -> V) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma' =>
    Sat cval env phi Gamma' (shiftE 1 0 rho) /\
    WellDenoted cval env phi (shiftE 1 0 rho) A /\
    IsTy (interp cval env phi (shiftE 1 0 rho) A) /\
    rho 0 ∈ˢ interp cval env phi (shiftE 1 0 rho) A
  end.

Theorem Sat_ext : forall cval env phi (Gamma : list Expr) {rho rho' : nat -> V},
  (forall i, rho i = rho' i) ->
  (Sat cval env phi Gamma rho <-> Sat cval env phi Gamma rho').
Proof.
  intros cval env phi Gamma.
  induction Gamma as [| A Gamma' IH]; intros rho rho' Heq; simpl; [tauto |].
  assert (Heq_sh : forall i, shiftE 1 0 rho i = shiftE 1 0 rho' i).
  { intro i. unfold shiftE. simpl. apply Heq. }
  rewrite (IH _ _ Heq_sh),
          (WellDenoted_ext cval env phi A Heq_sh),
          (interp_ext cval env phi A Heq_sh),
          (Heq 0).
  reflexivity.
Qed.

Theorem Sat_cons : forall cval env phi (A : Expr) (Gamma : list Expr) (x : V) (rho : nat -> V),
  Sat cval env phi (A :: Gamma) (push x rho) <->
  (Sat cval env phi Gamma rho /\
   WellDenoted cval env phi rho A /\
   IsTy (interp cval env phi rho A) /\
   x ∈ˢ interp cval env phi rho A).
Proof.
  intros cval env phi A Gamma x rho. simpl.
  assert (Hsh : forall i, shiftE 1 0 (push x rho) i = rho i) by apply shiftE_zero_push.
  rewrite (Sat_ext cval env phi Gamma Hsh),
          (WellDenoted_ext cval env phi A Hsh),
          (interp_ext cval env phi A Hsh).
  reflexivity.
Qed.

Theorem Sat_get : forall cval env phi (Gamma : list Expr) (i : nat) (A : Expr) (rho : nat -> V),
  Sat cval env phi Gamma rho ->
  nth_error Gamma i = Some A ->
  WellDenoted cval env phi (shiftE (S i) 0 rho) A /\
  IsTy (interp cval env phi (shiftE (S i) 0 rho) A) /\
  rho i ∈ˢ interp cval env phi (shiftE (S i) 0 rho) A.
Proof.
  intros cval env phi Gamma.
  induction Gamma as [| B Gamma' IH]; intros [| i] A rho Hsat Hnth; simpl in *; try discriminate.
  - inversion Hnth; subst B.
    destruct Hsat as [_ [Hw [HT Hmem]]].
    exact (conj Hw (conj HT Hmem)).
  - destruct Hsat as [Hsat' _].
    pose proof (IH i A (shiftE 1 0 rho) Hsat' Hnth) as [Hw [HT Hmem]].
    assert (Hsh : forall j, shiftE (S i) 0 (shiftE 1 0 rho) j = shiftE (S (S i)) 0 rho j).
    { intro j. unfold shiftE. simpl. f_equal. lia. }
    assert (Hrho : shiftE 1 0 rho i = rho (S i)).
    { unfold shiftE. simpl. f_equal. lia. }
    rewrite (WellDenoted_ext cval env phi A Hsh) in Hw.
    rewrite (interp_ext cval env phi A Hsh) in HT, Hmem.
    rewrite Hrho in Hmem.
    exact (conj Hw (conj HT Hmem)).
Qed.

(** ** 6. The Bridge: `WellDenoted` + `interp` implies `Denotes` *)

Theorem Denotes_natLit_of_wf : forall cval env phi (rho : nat -> V) (n : nat),
  natLit_wf env ->
  Denotes cval env phi rho (natLitToConstructor n) (interp_natLit cval phi n).
Proof.
  intros cval env phi rho n [ci0 [ci1 [H0 [Hl0 [H1 Hl1]]]]].
  induction n as [| k IH]; simpl.
  - pose proof (@Denotes_const _ _ cval env phi rho natZeroName [] ci0 H0) as Hc.
    rewrite Hl0 in Hc. apply Hc. reflexivity.
  - apply Denotes_app.
    + pose proof (@Denotes_const _ _ cval env phi rho natSuccName [] ci1 H1) as Hc.
      rewrite Hl1 in Hc. apply Hc. reflexivity.
    + apply Denotes_natLit. exact IH.
Qed.

Theorem Denotes_charList_of_wf : forall cval env phi (rho : nat -> V) (cs : list nat),
  strLit_wf env ->
  Denotes cval env phi rho (charListToConstructor cs) (interp_charList cval env phi cs).
Proof.
  intros cval env phi rho cs [Hnat [ciNil [ciCons [ciChar [ciOfNat [ciStr [HNil [HlNil [HCons [HlCons [HChar [HlChar [HOfNat [HlOfNat [HStr HlStr]]]]]]]]]]]]]]].
  induction cs as [| c rest IH]; simpl.
  - apply Denotes_app.
    + pose proof (@Denotes_const _ _ cval env phi rho listNilName [LZero] ciNil HNil) as Hc.
      unfold literalLevelParams; rewrite HNil. apply Hc. symmetry; exact HlNil.
    + pose proof (@Denotes_const _ _ cval env phi rho charName [] ciChar HChar) as Hc.
      rewrite HlChar in Hc. apply Hc. reflexivity.
  - apply Denotes_app; [| exact IH].
    apply Denotes_app.
    + apply Denotes_app.
      * pose proof (@Denotes_const _ _ cval env phi rho listConsName [LZero] ciCons HCons) as Hc.
        unfold literalLevelParams; rewrite HCons. apply Hc. symmetry; exact HlCons.
      * pose proof (@Denotes_const _ _ cval env phi rho charName [] ciChar HChar) as Hc.
        rewrite HlChar in Hc. apply Hc. reflexivity.
    + apply Denotes_app.
      * pose proof (@Denotes_const _ _ cval env phi rho charOfNatName [] ciOfNat HOfNat) as Hc.
        rewrite HlOfNat in Hc. apply Hc. reflexivity.
      * apply Denotes_natLit. apply Denotes_natLit_of_wf. exact Hnat.
Qed.

Theorem Denotes_strLit_of_wf : forall cval env phi (rho : nat -> V) (s : list nat),
  strLit_wf env ->
  Denotes cval env phi rho (strLitToConstructor s) (interp_strLit cval env phi s).
Proof.
  intros cval env phi rho s Hstr.
  pose proof Hstr as [_ [_ [_ [_ [_ [ciStr [_ [_ [_ [_ [_ [_ [_ [_ [HStr HlStr]]]]]]]]]]]]]]].
  unfold strLitToConstructor, interp_strLit.
  apply Denotes_app.
  - pose proof (@Denotes_const _ _ cval env phi rho stringOfListName [] ciStr HStr) as Hc.
    rewrite HlStr in Hc. apply Hc. reflexivity.
  - apply Denotes_charList_of_wf. exact Hstr.
Qed.

Theorem Denotes_of_WellDenoted : forall cval env phi (e : Expr) (rho : nat -> V),
  WellDenoted cval env phi rho e ->
  Denotes cval env phi rho e (interp cval env phi rho e).
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros rho Hw; simpl in *.
  - apply Denotes_bvar.
  - contradiction.
  - apply Denotes_sort.
  - destruct Hw as [ci [Hfind Hlen]].
    rewrite Hfind.
    exact (@Denotes_const _ _ cval env phi rho c us ci Hfind Hlen).
  - destruct Hw as [Hwf [Hwa _]].
    exact (Denotes_app (IHf rho Hwf) (IHa rho Hwa)).
  - destruct Hw as [HwA [_ [Hwb _]]].
    apply Denotes_lam; [exact (IHA rho HwA) |].
    intros x Hx. exact (IHb (push x rho) (Hwb x Hx)).
  - destruct Hw as [HwA [_ [HwB _]]].
    apply Denotes_pi; [exact (IHA rho HwA) |].
    intros x Hx. exact (IHB (push x rho) (HwB x Hx)).
  - destruct Hw as [Hwv Hwb].
    exact (Denotes_letE T (IHv rho Hwv) (IHb _ Hwb)).
  - apply Denotes_natLit. apply Denotes_natLit_of_wf. exact Hw.
  - apply Denotes_strLit. apply Denotes_strLit_of_wf. exact Hw.
  - destruct Hw as [[entry Hproj] Hwsub].
    exact (@Denotes_proj_table _ _ cval env phi rho T i sub entry _ Hproj (IHsub rho Hwsub)).
Qed.

(** ** 7. Environment Models and Bridge to `Model` *)

(** Only definitions delta-unfold. Recursors must select an installed
    constructor rule; their first rule is not a definition body. *)
Definition const_value (ci : ConstantInfo) : option Expr :=
  match ci with
  | CIDefn _ v _ => Some v
  | _ => None
  end.

Record EnvModel (env : Env) : Type := mkEnvModel {
  em_cval : Name -> (Name -> nat) -> V;
  em_cval_congr :
    forall (c : Name) (psi1 psi2 : Name -> nat),
      (forall n, psi1 n = psi2 n) ->
      em_cval c psi1 = em_cval c psi2;
  em_type_ok :
    forall (c : Name) (ci : ConstantInfo),
      Env_find env c = Some ci ->
      forall (phi : Name -> nat) (rho : nat -> V) (ls : list Level),
        length ls = length (cv_lparams (toConstantVal ci)) ->
        WellDenoted em_cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) /\
        IsTy (interp em_cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))) /\
        interp em_cval env phi rho (EConst c ls) ∈ˢ
          interp em_cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)));
  em_mem :
    forall c : ConstantInfo, In c (env_consts env) ->
      forall (phi : Name -> nat) (rho : nat -> V),
        WellDenoted em_cval env phi rho (cv_type (toConstantVal c)) /\
        em_cval (ci_name c) phi ∈ˢ interp em_cval env phi rho (cv_type (toConstantVal c));
  em_unfold :
    forall (c : Name) (ci : ConstantInfo) (v : Expr),
      Env_find env c = Some ci ->
      const_value ci = Some v ->
      forall (phi : Name -> nat) (rho : nat -> V) (ls : list Level),
        length ls = length (cv_lparams (toConstantVal ci)) ->
        WellDenoted em_cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls v) /\
        em_cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
          interp em_cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls v);
  em_false_empty :
    forall (ci : ConstantInfo) (psi : Name -> nat),
      Env_find env falseName = Some ci ->
      em_cval falseName psi = empty;
  em_empty_empty :
    forall (ci : ConstantInfo) (psi : Name -> nat),
      Env_find env emptyName = Some ci ->
      em_cval emptyName psi = empty;
  em_eq_law :
    forall (ci : ConstantInfo) (u : Level) (phi : Name -> nat) (A a b : V),
      Env_find env eqName = Some ci ->
      A ∈ˢ typeU (Level_eval phi u) ->
      a ∈ˢ A ->
      b ∈ˢ A ->
      app (app (app (em_cval eqName (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b = eqv a b
}.

(** Every `EnvModel env` immediately yields a `Model env` (ConLeche/Model/Denotes.lean) *)
Definition Model_of_EnvModel (env : Env) (m : EnvModel env) : Model env.
Proof.
  refine (mkModel (env := env) (model_cval := em_cval m) _ _ _).
  - (* model_mem *)
    intros c HIn phi rho.
    destruct (@em_mem env m c HIn phi rho) as [Hw Hmem].
    exists (interp (em_cval m) env phi rho (cv_type (toConstantVal c))).
    split; [exact (@Denotes_of_WellDenoted _ _ _ _ _ Hw) | exact Hmem].
  - (* model_false_empty *)
    intros phi rho F HD.
    inversion HD; subst.
    match goal with
    | [ Hfind : Env_find env falseName = Some ?ci |- _ ] =>
      exact (@em_false_empty env m ci (Level_substFn phi (cv_lparams (toConstantVal ci)) []) Hfind)
    end.
  - (* model_eq_equality *)
    intros u phi rho E A a b HD HA Ha Hb.
    inversion HD; subst.
    match goal with
    | [ Hfind : Env_find env eqName = Some ?ci |- _ ] =>
      exact (@em_eq_law env m ci u phi A a b Hfind HA Ha Hb)
    end.
Defined.

(** ** 8. Semantic Judgments for Reduction, DefEq, DefEqIn, and Type Inference *)

Definition RedSem (env : Env) (m : EnvModel env) (phi : Name -> nat)
    (Gamma : list Expr) (e e' : Expr) : Prop :=
  forall rho : nat -> V,
    Sat (em_cval m) env phi Gamma rho ->
    WellDenoted (em_cval m) env phi rho e ->
    interp (em_cval m) env phi rho e <> pt ->
    WellDenoted (em_cval m) env phi rho e' /\
    interp (em_cval m) env phi rho e = interp (em_cval m) env phi rho e'.

Definition DefEqSem (env : Env) (m : EnvModel env) (phi : Name -> nat)
    (Gamma : list Expr) (a b : Expr) : Prop :=
  forall rho : nat -> V,
    Sat (em_cval m) env phi Gamma rho ->
    WellDenoted (em_cval m) env phi rho a ->
    WellDenoted (em_cval m) env phi rho b ->
    interp (em_cval m) env phi rho a <> pt ->
    interp (em_cval m) env phi rho b <> pt ->
    interp (em_cval m) env phi rho a = interp (em_cval m) env phi rho b.

Definition DefEqInSem (env : Env) (m : EnvModel env) (phi : Name -> nat)
    (Gamma : list Expr) (T a b : Expr) : Prop :=
  forall rho : nat -> V,
    Sat (em_cval m) env phi Gamma rho ->
    WellDenoted (em_cval m) env phi rho T ->
    IsTy (interp (em_cval m) env phi rho T) ->
    WellDenoted (em_cval m) env phi rho a ->
    WellDenoted (em_cval m) env phi rho b ->
    interp (em_cval m) env phi rho a ∈ˢ interp (em_cval m) env phi rho T ->
    interp (em_cval m) env phi rho b ∈ˢ interp (em_cval m) env phi rho T ->
    interp (em_cval m) env phi rho a = interp (em_cval m) env phi rho b.

Definition InferSem (env : Env) (m : EnvModel env) (phi : Name -> nat)
    (Gamma : list Expr) (e T : Expr) : Prop :=
  forall rho : nat -> V,
    Sat (em_cval m) env phi Gamma rho ->
    WellDenoted (em_cval m) env phi rho e /\
    WellDenoted (em_cval m) env phi rho T /\
    IsTy (interp (em_cval m) env phi rho T) /\
    interp (em_cval m) env phi rho e ∈ˢ interp (em_cval m) env phi rho T.

(** ** 9. Level Instantiation (`interp_instL`, `WellDenoted_instL`) and Environment Extension *)

Unset Implicit Arguments.

Theorem interp_natLit_phi_congr : forall (cval : Name -> (Name -> nat) -> V)
    (phi1 phi2 : Name -> nat) (n : nat),
  interp_natLit cval phi1 n = interp_natLit cval phi2 n.
Proof.
  intros cval phi1 phi2 n.
  induction n as [| k IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma literal_levels_zero : forall phi ps n,
  Level_substFn phi ps [LZero] n = 0.
Proof.
  intros phi [|p ps] n; unfold Level_substFn; simpl; [reflexivity|].
  destruct (Name_eqb p n); [reflexivity|destruct ps; reflexivity].
Qed.

Theorem interp_charList_phi_congr : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi1 phi2 : Name -> nat) (cs : list nat),
  interp_charList cval env phi1 cs = interp_charList cval env phi2 cs.
Proof.
  intros cval Hcongr env phi1 phi2 cs.
  assert (H1 : forall c ps,
    cval c (Level_substFn phi1 ps [LZero]) =
    cval c (Level_substFn phi2 ps [LZero])).
  { intros c ps. apply Hcongr. intro n; rewrite !literal_levels_zero; reflexivity. }
  induction cs as [| c rest IH]; simpl.
  - rewrite !H1. reflexivity.
  - rewrite !H1, (interp_natLit_phi_congr cval phi1 phi2 c), IH. reflexivity.
Qed.

Theorem interp_strLit_phi_congr : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi1 phi2 : Name -> nat) (s : list nat),
  interp_strLit cval env phi1 s = interp_strLit cval env phi2 s.
Proof.
  intros cval Hcongr env phi1 phi2 s. unfold interp_strLit.
  rewrite (interp_charList_phi_congr cval Hcongr env phi1 phi2 s).
  reflexivity.
Qed.

Theorem interp_instL : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi : Name -> nat) (ks : list Name) (ls : list Level)
    (e : Expr) (rho : nat -> V),
  interp cval env phi rho (instL ks ls e) =
  interp cval env (Level_substFn phi ks ls) rho e.
Proof.
  intros cval Hcongr env phi ks ls e.
  induction e as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intro rho; simpl; auto.
  - rewrite Level_eval_subst. reflexivity.
  - destruct (Env_find env c) as [ci |]; [| reflexivity].
    apply Hcongr. intro n. apply Level_substFn_comp.
  - rewrite IHf, IHa. reflexivity.
  - rewrite IHA. apply lamV_congr. intros x _. apply IHb.
  - rewrite IHA. apply piV_congr. intros x _. apply IHB.
  - rewrite IHv, IHb. reflexivity.
  - apply interp_natLit_phi_congr.
  - apply (interp_strLit_phi_congr cval Hcongr).
  - rewrite IHsub. reflexivity.
Qed.

Theorem WellDenoted_instL : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi : Name -> nat) (ks : list Name) (ls : list Level)
    (e : Expr) (rho : nat -> V),
  WellDenoted cval env phi rho (instL ks ls e) <->
  WellDenoted cval env (Level_substFn phi ks ls) rho e.
Proof.
  intros cval Hcongr env phi ks ls e.
  induction e as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intro rho; simpl; try tauto.
  - (* EConst *)
    rewrite length_map. reflexivity.
  - (* EApp *)
    rewrite (IHf rho), (IHa rho), !(interp_instL cval Hcongr env phi ks ls). reflexivity.
  - (* ELam *)
    rewrite (IHA rho), !(interp_instL cval Hcongr env phi ks ls).
    split; intros [H1 [H2 [H3 [B [H4 H5]]]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx. apply (IHb (push x rho)). exact (H3 x Hx).
    + exists B. split; [| exact H5].
      intros x Hx. rewrite <- (interp_instL cval Hcongr env phi ks ls b (push x rho)).
      exact (H4 x Hx).
    + intros x Hx. apply (IHb (push x rho)). exact (H3 x Hx).
    + exists B. split; [| exact H5].
      intros x Hx. rewrite (interp_instL cval Hcongr env phi ks ls b (push x rho)).
      exact (H4 x Hx).
  - (* EForall *)
    rewrite (IHA rho), !(interp_instL cval Hcongr env phi ks ls).
    split; intros [H1 [H2 [H3 H4]]];
      (split; [exact H1 | split; [exact H2 | split]]).
    + intros x Hx. apply (IHB (push x rho)). exact (H3 x Hx).
    + intros x Hx. rewrite <- (interp_instL cval Hcongr env phi ks ls B (push x rho)).
      exact (H4 x Hx).
    + intros x Hx. apply (IHB (push x rho)). exact (H3 x Hx).
    + intros x Hx. rewrite (interp_instL cval Hcongr env phi ks ls B (push x rho)).
      exact (H4 x Hx).
  - (* ELet *)
    rewrite (IHv rho), (interp_instL cval Hcongr env phi ks ls v rho), (IHb _).
    reflexivity.
  - (* EProj *)
    rewrite (IHsub rho). reflexivity.
Qed.

(** Extending `cval` and `env` with a fresh constant preserves `interp` and `WellDenoted` *)
Definition extend_cval (cval : Name -> (Name -> nat) -> V) (n0 : Name)
    (val0 : (Name -> nat) -> V) (c : Name) (psi : Name -> nat) : V :=
  if Name_eqb n0 c then val0 psi else cval c psi.

Theorem Env_find_prepend_other : forall {env : Env} {ci ci_c : ConstantInfo} {c : Name},
  Env_find env (ci_name ci) = None ->
  Env_find env c = Some ci_c ->
  Name_eqb (ci_name ci) c = false /\
  Env_find (mkEnv (ci :: env_consts env) (env_tables env)) c = Some ci_c.
Proof.
  intros env ci ci_c c Hfresh Hfind.
  destruct (Name_eqb (ci_name ci) c) eqn:E.
  - apply Name_eqb_eq in E. subst c. congruence.
  - split; [reflexivity |].
    unfold Env_find in *. simpl. rewrite E. exact Hfind.
Qed.

Theorem Env_findProj_prepend : forall {env : Env} {ci : ConstantInfo} {T : Name} {i : nat} {entry : ProjEntry},
  Env_find env (ci_name ci) = None ->
  Env_findProj env T i = Some entry ->
  Env_findProj (mkEnv (ci :: env_consts env) (env_tables env)) T i = Some entry.
Proof.
  intros env ci T i entry Hfresh Hproj.
  unfold Env_findProj, Env_findTable in *.
  destruct (Env_find env T) as [ci_T |] eqn:HT; [| discriminate].
  pose proof (proj2 (Env_find_prepend_other Hfresh HT)) as HT'.
  rewrite HT'. exact Hproj.
Qed.

Theorem natLit_wf_prepend : forall {env : Env} {ci : ConstantInfo},
  Env_find env (ci_name ci) = None ->
  natLit_wf env ->
  natLit_wf (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros env ci Hfresh [ci0 [ci1 [H0 [Hl0 [H1 Hl1]]]]].
  exists ci0, ci1.
  pose proof (proj2 (Env_find_prepend_other Hfresh H0)) as H0'.
  pose proof (proj2 (Env_find_prepend_other Hfresh H1)) as H1'.
  exact (conj H0' (conj Hl0 (conj H1' Hl1))).
Qed.

Theorem strLit_wf_prepend : forall {env : Env} {ci : ConstantInfo},
  Env_find env (ci_name ci) = None ->
  strLit_wf env ->
  strLit_wf (mkEnv (ci :: env_consts env) (env_tables env)).
Proof.
  intros env ci Hfresh [Hnat [ciNil [ciCons [ciChar [ciOfNat [ciStr [HNil [HlNil [HCons [HlCons [HChar [HlChar [HOfNat [HlOfNat [HStr HlStr]]]]]]]]]]]]]]].
  split; [exact (natLit_wf_prepend Hfresh Hnat) |].
  exists ciNil, ciCons, ciChar, ciOfNat, ciStr.
  pose proof (proj2 (Env_find_prepend_other Hfresh HNil)) as HNil'.
  pose proof (proj2 (Env_find_prepend_other Hfresh HCons)) as HCons'.
  pose proof (proj2 (Env_find_prepend_other Hfresh HChar)) as HChar'.
  pose proof (proj2 (Env_find_prepend_other Hfresh HOfNat)) as HOfNat'.
  pose proof (proj2 (Env_find_prepend_other Hfresh HStr)) as HStr'.
  repeat split; assumption.
Qed.

Theorem extend_cval_other : forall cval {env : Env} {ci ci_c : ConstantInfo} val0 {c : Name} psi,
  Env_find env (ci_name ci) = None ->
  Env_find env c = Some ci_c ->
  extend_cval cval (ci_name ci) val0 c psi = cval c psi.
Proof.
  intros cval env ci ci_c val0 c psi Hfresh Hfind.
  unfold extend_cval.
  rewrite (proj1 (Env_find_prepend_other Hfresh Hfind)).
  reflexivity.
Qed.

Theorem interp_natLit_extend : forall cval {env : Env} {ci : ConstantInfo} val0 phi (n : nat),
  Env_find env (ci_name ci) = None ->
  natLit_wf env ->
  interp_natLit (extend_cval cval (ci_name ci) val0) phi n = interp_natLit cval phi n.
Proof.
  intros cval env ci val0 phi n Hfresh [ci0 [ci1 [H0 [_ [H1 _]]]]].
  induction n as [| k IH]; simpl.
  - rewrite (extend_cval_other cval val0 _ Hfresh H0). reflexivity.
  - rewrite (extend_cval_other cval val0 _ Hfresh H1), IH. reflexivity.
Qed.

Theorem interp_charList_extend : forall cval {env : Env} {ci : ConstantInfo} val0 phi (cs : list nat),
  Env_find env (ci_name ci) = None ->
  strLit_wf env ->
  interp_charList (extend_cval cval (ci_name ci) val0) (mkEnv (ci :: env_consts env) (env_tables env)) phi cs = interp_charList cval env phi cs.
Proof.
  intros cval env ci val0 phi cs Hfresh Hstr.
  pose proof Hstr as [Hnat [ciNil [ciCons [ciChar [ciOfNat [ciStr [HNil [_ [HCons [_ [HChar [_ [HOfNat [_ [HStr _]]]]]]]]]]]]]]].
  assert (hp : forall c0 ci0, Env_find env c0 = Some ci0 ->
    literalLevelParams (mkEnv (ci :: env_consts env) (env_tables env)) c0 = literalLevelParams env c0).
  { intros c0 ci0 hf; unfold literalLevelParams;
    rewrite (proj2 (Env_find_prepend_other Hfresh hf)), hf; reflexivity. }
  induction cs as [| c rest IH]; simpl.
  all: rewrite ?(hp _ _ HNil), ?(hp _ _ HCons).
  - rewrite (extend_cval_other cval val0 _ Hfresh HNil),
            (extend_cval_other cval val0 _ Hfresh HChar).
    reflexivity.
  - rewrite (extend_cval_other cval val0 _ Hfresh HCons),
            (extend_cval_other cval val0 _ Hfresh HChar),
            (extend_cval_other cval val0 _ Hfresh HOfNat),
            (interp_natLit_extend cval val0 phi c Hfresh Hnat), IH.
    reflexivity.
Qed.

Theorem interp_strLit_extend : forall cval {env : Env} {ci : ConstantInfo} val0 phi (s : list nat),
  Env_find env (ci_name ci) = None ->
  strLit_wf env ->
  interp_strLit (extend_cval cval (ci_name ci) val0) (mkEnv (ci :: env_consts env) (env_tables env)) phi s = interp_strLit cval env phi s.
Proof.
  intros cval env ci val0 phi s Hfresh Hstr.
  pose proof Hstr as [_ [_ [_ [_ [_ [ciStr [_ [_ [_ [_ [_ [_ [_ [_ [HStr _]]]]]]]]]]]]]]].
  unfold interp_strLit.
  rewrite (extend_cval_other cval val0 _ Hfresh HStr),
          (interp_charList_extend cval val0 phi s Hfresh Hstr).
  reflexivity.
Qed.

Theorem interp_WellDenoted_extend : forall cval (env : Env) (ci : ConstantInfo)
    (val0 : (Name -> nat) -> V) (phi : Name -> nat) (e : Expr) (rho : nat -> V),
  Env_find env (ci_name ci) = None ->
  WellDenoted cval env phi rho e ->
  let cval' := extend_cval cval (ci_name ci) val0 in
  let env' := mkEnv (ci :: env_consts env) (env_tables env) in
  interp cval' env' phi rho e = interp cval env phi rho e /\
  WellDenoted cval' env' phi rho e.
Proof.
  intros cval env ci val0 phi e.
  induction e as [i | idx ty IHty | u | c us | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros rho Hfresh Hw; simpl in *.
  - split; [reflexivity | exact I].
  - contradiction.
  - split; [reflexivity | exact I].
  - destruct Hw as [ci_c [Hfind Hlen]].
    destruct (Env_find_prepend_other Hfresh Hfind) as [Hne Hfind'].
    rewrite Hfind', Hfind.
    unfold extend_cval. rewrite Hne.
    split; [reflexivity | exists ci_c; exact (conj eq_refl Hlen)].
  - destruct Hw as [Hwf [Hwa [p [A [B [Hslot [Hmem [Hp HT]]]]]]]].
    destruct (IHf rho Hfresh Hwf) as [Heqf Hwf'].
    destruct (IHa rho Hfresh Hwa) as [Heqa Hwa'].
    split.
    + rewrite Heqf, Heqa. reflexivity.
    + split; [exact Hwf' | split; [exact Hwa' |]].
      exists p, A, B. rewrite Heqf, Heqa.
      exact (conj Hslot (conj Hmem (conj Hp HT))).
  - destruct Hw as [HwA [HTA [Hwb [B [Hfib HTB]]]]].
    destruct (IHA rho Hfresh HwA) as [HeqA HwA'].
    split.
    + rewrite HeqA. apply lamV_congr. intros x Hx.
      exact (proj1 (IHb (push x rho) Hfresh (Hwb x Hx))).
    + rewrite HeqA. split; [exact HwA' | split; [exact HTA | split]].
      * intros x Hx. exact (proj2 (IHb (push x rho) Hfresh (Hwb x Hx))).
      * exists B. split; [| exact HTB].
        intros x Hx. rewrite (proj1 (IHb (push x rho) Hfresh (Hwb x Hx))).
        exact (Hfib x Hx).
  - destruct Hw as [HwA [HTA [HwB HTB]]].
    destruct (IHA rho Hfresh HwA) as [HeqA HwA'].
    split.
    + rewrite HeqA. apply piV_congr. intros x Hx.
      exact (proj1 (IHB (push x rho) Hfresh (HwB x Hx))).
    + rewrite HeqA. split; [exact HwA' | split; [exact HTA | split]].
      * intros x Hx. exact (proj2 (IHB (push x rho) Hfresh (HwB x Hx))).
      * intros x Hx. rewrite (proj1 (IHB (push x rho) Hfresh (HwB x Hx))).
        exact (HTB x Hx).
  - destruct Hw as [Hwv Hwb].
    destruct (IHv rho Hfresh Hwv) as [Heqv Hwv'].
    rewrite Heqv.
    destruct (IHb (push (interp cval env phi rho v) rho) Hfresh Hwb) as [Heqb Hwb'].
    exact (conj Heqb (conj Hwv' Hwb')).
  - split; [exact (interp_natLit_extend cval val0 phi n Hfresh Hw) | exact (natLit_wf_prepend Hfresh Hw)].
  - split; [exact (interp_strLit_extend cval val0 phi s Hfresh Hw) | exact (strLit_wf_prepend Hfresh Hw)].
  - destruct Hw as [[entry Hproj] Hwsub].
    destruct (IHsub rho Hfresh Hwsub) as [Heqsub Hwsub'].
    split; [rewrite Heqsub; reflexivity |].
    split; [exists entry; exact (Env_findProj_prepend Hfresh Hproj) | exact Hwsub'].
Qed.

Theorem Level_eval_phi_congr : forall (phi1 phi2 : Name -> nat) (u : Level),
  (forall n, phi1 n = phi2 n) ->
  Level_eval phi1 u = Level_eval phi2 u.
Proof.
  intros phi1 phi2 u Hphi.
  induction u; simpl; f_equal; auto.
Qed.

Theorem interp_phi_congr : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi1 phi2 : Name -> nat) (e : Expr) (rho : nat -> V),
  (forall n, phi1 n = phi2 n) ->
  interp cval env phi1 rho e = interp cval env phi2 rho e.
Proof.
  intros cval Hcongr env phi1 phi2 e.
  induction e as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros rho Hphi; simpl; auto.
  - rewrite (Level_eval_phi_congr phi1 phi2 u Hphi). reflexivity.
  - destruct (Env_find env c) as [ci |]; [| reflexivity].
    apply Hcongr. intro n. unfold Level_substFn.
    apply Level_eval_phi_congr. exact Hphi.
  - rewrite (IHf rho Hphi), (IHa rho Hphi). reflexivity.
  - rewrite (IHA rho Hphi). apply lamV_congr. intros x _. apply (IHb (push x rho) Hphi).
  - rewrite (IHA rho Hphi). apply piV_congr. intros x _. apply (IHB (push x rho) Hphi).
  - rewrite (IHv rho Hphi), (IHb _ Hphi). reflexivity.
  - apply interp_natLit_phi_congr.
  - apply (interp_strLit_phi_congr cval Hcongr).
  - rewrite (IHsub rho Hphi). reflexivity.
Qed.

Theorem interp_bounded_ext : forall cval env phi (e : Expr) (k : nat) (rho1 rho2 : nat -> V),
  looseBVarsBounded k e = true ->
  (forall i, i < k -> rho1 i = rho2 i) ->
  interp cval env phi rho1 e = interp cval env phi rho2 e.
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros k rho1 rho2 Hk Hrho; simpl in *; auto.
  - apply Nat.ltb_lt in Hk. exact (Hrho i Hk).
  - apply andb_true_iff in Hk as [H1 H2].
    rewrite (IHf k rho1 rho2 H1 Hrho), (IHa k rho1 rho2 H2 Hrho). reflexivity.
  - apply andb_true_iff in Hk as [H1 H2].
    rewrite (IHA k rho1 rho2 H1 Hrho).
    apply lamV_congr. intros x _.
    apply (IHb (S k) (push x rho1) (push x rho2) H2).
    intros [| j] Hj; simpl; [reflexivity | apply Hrho; lia].
  - apply andb_true_iff in Hk as [H1 H2].
    rewrite (IHA k rho1 rho2 H1 Hrho).
    apply piV_congr. intros x _.
    apply (IHB (S k) (push x rho1) (push x rho2) H2).
    intros [| j] Hj; simpl; [reflexivity | apply Hrho; lia].
  - apply andb_true_iff in Hk as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    rewrite (IHv k rho1 rho2 H2 Hrho).
    apply (IHb (S k) _ _ H3).
    intros [| j] Hj; simpl; [reflexivity | apply Hrho; lia].
  - rewrite (IHsub k rho1 rho2 Hk Hrho). reflexivity.
Qed.

Theorem interp_closed : forall cval env phi (e : Expr) (rho1 rho2 : nat -> V),
  looseBVarsBounded 0 e = true ->
  interp cval env phi rho1 e = interp cval env phi rho2 e.
Proof.
  intros cval env phi e rho1 rho2 H0.
  apply (interp_bounded_ext cval env phi e 0 rho1 rho2 H0).
  intros i Hi; lia.
Qed.

Theorem WellDenoted_bounded_ext : forall cval env phi (e : Expr) (k : nat) (rho1 rho2 : nat -> V),
  looseBVarsBounded k e = true ->
  (forall i, i < k -> rho1 i = rho2 i) ->
  (WellDenoted cval env phi rho1 e <-> WellDenoted cval env phi rho2 e).
Proof.
  intros cval env phi e.
  induction e as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T IHT v IHv b IHb | [n | s] | T i sub IHsub];
    intros k rho1 rho2 Hk Hrho; simpl in *; try tauto.
  - apply andb_true_iff in Hk as [H1 H2].
    rewrite (IHf k rho1 rho2 H1 Hrho), (IHa k rho1 rho2 H2 Hrho),
            (interp_bounded_ext cval env phi f k rho1 rho2 H1 Hrho),
            (interp_bounded_ext cval env phi a k rho1 rho2 H2 Hrho).
    reflexivity.
  - apply andb_true_iff in Hk as [H1 H2].
    assert (Hpush : forall x i, i < S k -> push x rho1 i = push x rho2 i).
    { intros x [| j] Hj; simpl; [reflexivity | apply Hrho; lia]. }
    rewrite (IHA k rho1 rho2 H1 Hrho),
            (interp_bounded_ext cval env phi A k rho1 rho2 H1 Hrho).
    split; intros [Ha1 [Ha2 [Ha3 [B [Ha4 Ha5]]]]];
      (split; [exact Ha1 | split; [exact Ha2 | split]]).
    + intros x Hx. apply (IHb (S k) (push x rho1) (push x rho2) H2 (Hpush x)). exact (Ha3 x Hx).
    + exists B. split; [| exact Ha5].
      intros x Hx. rewrite <- (interp_bounded_ext cval env phi b (S k) (push x rho1) (push x rho2) H2 (Hpush x)).
      exact (Ha4 x Hx).
    + intros x Hx. apply (IHb (S k) (push x rho1) (push x rho2) H2 (Hpush x)). exact (Ha3 x Hx).
    + exists B. split; [| exact Ha5].
      intros x Hx. rewrite (interp_bounded_ext cval env phi b (S k) (push x rho1) (push x rho2) H2 (Hpush x)).
      exact (Ha4 x Hx).
  - apply andb_true_iff in Hk as [H1 H2].
    assert (Hpush : forall x i, i < S k -> push x rho1 i = push x rho2 i).
    { intros x [| j] Hj; simpl; [reflexivity | apply Hrho; lia]. }
    rewrite (IHA k rho1 rho2 H1 Hrho),
            (interp_bounded_ext cval env phi A k rho1 rho2 H1 Hrho).
    split; intros [Ha1 [Ha2 [Ha3 Ha4]]];
      (split; [exact Ha1 | split; [exact Ha2 | split]]).
    + intros x Hx. apply (IHB (S k) (push x rho1) (push x rho2) H2 (Hpush x)). exact (Ha3 x Hx).
    + intros x Hx. rewrite <- (interp_bounded_ext cval env phi B (S k) (push x rho1) (push x rho2) H2 (Hpush x)).
      exact (Ha4 x Hx).
    + intros x Hx. apply (IHB (S k) (push x rho1) (push x rho2) H2 (Hpush x)). exact (Ha3 x Hx).
    + intros x Hx. rewrite (interp_bounded_ext cval env phi B (S k) (push x rho1) (push x rho2) H2 (Hpush x)).
      exact (Ha4 x Hx).
  - apply andb_true_iff in Hk as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    assert (Hpush : forall x i, i < S k -> push x rho1 i = push x rho2 i).
    { intros x [| j] Hj; simpl; [reflexivity | apply Hrho; lia]. }
    rewrite (IHv k rho1 rho2 H2 Hrho),
            (interp_bounded_ext cval env phi v k rho1 rho2 H2 Hrho),
            (IHb (S k) _ _ H3 (Hpush _)).
    reflexivity.
  - rewrite (IHsub k rho1 rho2 Hk Hrho). reflexivity.
Qed.

Theorem WellDenoted_closed : forall cval env phi (e : Expr) (rho1 rho2 : nat -> V),
  looseBVarsBounded 0 e = true ->
  (WellDenoted cval env phi rho1 e <-> WellDenoted cval env phi rho2 e).
Proof.
  intros cval env phi e rho1 rho2 H0.
  apply (WellDenoted_bounded_ext cval env phi e 0 rho1 rho2 H0).
  intros i Hi; lia.
Qed.

(** ** 10. Canonical Set Witness for Sort-Ending Π-Telescopes (`sortTeleVal`) *)

Fixpoint sortTeleVal (cval : Name -> (Name -> nat) -> V) (env : Env)
    (phi : Name -> nat) (rho : nat -> V) (T : Expr) : V :=
  match T with
  | ESort _ => empty
  | EForall A B =>
    lamV (interp cval env phi rho A)
         (fun x => sortTeleVal cval env phi (push x rho) B)
  | _ => empty
  end.

Theorem sortTeleVal_phi_congr : forall (cval : Name -> (Name -> nat) -> V)
    (Hcongr : forall c psi1 psi2, (forall n, psi1 n = psi2 n) -> cval c psi1 = cval c psi2)
    (env : Env) (phi1 phi2 : Name -> nat) (T : Expr) (rho : nat -> V),
  (forall n, phi1 n = phi2 n) ->
  sortTeleVal cval env phi1 rho T = sortTeleVal cval env phi2 rho T.
Proof.
  intros cval Hcongr env phi1 phi2 T.
  induction T as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T0 IHT v IHv b IHb | l | s i sub IHsub];
    intros rho Hphi; simpl; auto.
  rewrite (interp_phi_congr cval Hcongr env phi1 phi2 A rho Hphi).
  apply lamV_congr. intros x _. apply (IHB (push x rho) Hphi).
Qed.

Theorem sortTeleVal_bounded_ext : forall cval env phi (T : Expr) (k : nat) (rho1 rho2 : nat -> V),
  looseBVarsBounded k T = true ->
  (forall i, i < k -> rho1 i = rho2 i) ->
  sortTeleVal cval env phi rho1 T = sortTeleVal cval env phi rho2 T.
Proof.
  intros cval env phi T.
  induction T as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T0 IHT v IHv b IHb | l | s i sub IHsub];
    intros k rho1 rho2 Hk Hrho; simpl in *; auto.
  apply andb_true_iff in Hk as [H1 H2].
  rewrite (interp_bounded_ext cval env phi A k rho1 rho2 H1 Hrho).
  apply lamV_congr. intros x _.
  apply (IHB (S k) (push x rho1) (push x rho2) H2).
  intros [| j] Hj; simpl; [reflexivity | apply Hrho; lia].
Qed.

Theorem sortTeleVal_closed : forall cval env phi (T : Expr) (rho1 rho2 : nat -> V),
  looseBVarsBounded 0 T = true ->
  sortTeleVal cval env phi rho1 T = sortTeleVal cval env phi rho2 T.
Proof.
  intros cval env phi T rho1 rho2 H0.
  apply (sortTeleVal_bounded_ext cval env phi T 0 rho1 rho2 H0).
  intros i Hi; lia.
Qed.

Theorem sortTeleVal_mem : forall cval env phi (T : Expr) (rho : nat -> V),
  isSortTele T = true ->
  WellDenoted cval env phi rho T ->
  sortTeleVal cval env phi rho T ∈ˢ interp cval env phi rho T.
Proof.
  intros cval env phi T.
  induction T as [i | idx ty IHty | u | c vs | f IHf a IHa | A IHA b IHb | A IHA B IHB | T0 IHT v IHv b IHb | l | s i sub IHsub];
    intros rho Htele Hw; simpl in *; try discriminate.
  - (* ESort *)
    apply empty_mem_typeU.
  - (* EForall *)
    destruct Hw as [HwA [HTA [HwB HTB]]].
    apply lamV_mem.
    + intros x Hx. exact (IHB (push x rho) Htele (HwB x Hx)).
    + exact HTB.
Qed.

End SemanticsSection.

