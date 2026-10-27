(** * Denotes.v: Term Denotation and Environment Model Specification
    Ported from:
    - ConLeche/Denotes.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.

Import ListNotations.
Set Implicit Arguments.

Section DenotesSection.

Context {V : Type} `{ST : SetTheory V}.

(** Extend a variable environment: innermost binder gets x, others shift up by 1 *)
Definition push (x : V) (rho : nat -> V) (i : nat) : V :=
  match i with
  | 0 => x
  | S j => rho j
  end.

(** `Denotes cval env phi rho e v`: the checker term `e` denotes the set `v`
    (ConLeche/Denotes.lean:L123-L185) *)
Inductive Denotes (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat) :
    (nat -> V) -> Expr -> V -> Prop :=
  | Denotes_bvar : forall (rho : nat -> V) (i : nat),
      Denotes cval env phi rho (EBVar i) (rho i)
  | Denotes_sort : forall (rho : nat -> V) (u : Level),
      Denotes cval env phi rho (ESort u) (typeU (Level_eval phi u))
  | Denotes_const : forall (rho : nat -> V) (n : Name) (us : list Level) (ci : ConstantInfo),
      Env_find env n = Some ci ->
      length us = length (cv_lparams (toConstantVal ci)) ->
      Denotes cval env phi rho (EConst n us)
        (cval n (Level_substFn phi (cv_lparams (toConstantVal ci)) us))
  | Denotes_app : forall (rho : nat -> V) (f a : Expr) (F X : V),
      Denotes cval env phi rho f F ->
      Denotes cval env phi rho a X ->
      Denotes cval env phi rho (EApp f a) (app F X)
  | Denotes_lam : forall (rho : nat -> V) (ty body : Expr) (A : V) (F : V -> V),
      Denotes cval env phi rho ty A ->
      (forall x, x ∈ˢ A -> Denotes cval env phi (push x rho) body (F x)) ->
      Denotes cval env phi rho (ELam ty body) (lamV A F)
  | Denotes_pi : forall (rho : nat -> V) (ty body : Expr) (A : V) (B : V -> V),
      Denotes cval env phi rho ty A ->
      (forall x, x ∈ˢ A -> Denotes cval env phi (push x rho) body (B x)) ->
      Denotes cval env phi rho (EForall ty body) (piV A B)
  | Denotes_letE : forall (rho : nat -> V) (ty v body : Expr) (Y X : V),
      Denotes cval env phi rho v Y ->
      Denotes cval env phi (push Y rho) body X ->
      Denotes cval env phi rho (ELet ty v body) X
  | Denotes_proj_table : forall (rho : nat -> V) (T : Name) (i : nat) (e : Expr)
      (entry : ProjEntry) (P : V),
      Env_findProj env T i = Some entry ->
      Denotes cval env phi rho e P ->
      Denotes cval env phi rho (EProj T i e) (field (S i) P)
  | Denotes_natLit : forall (rho : nat -> V) (n : nat) (X : V),
      Denotes cval env phi rho (natLitToConstructor n) X ->
      Denotes cval env phi rho (ELit (LitNat n)) X
  | Denotes_strLit : forall (rho : nat -> V) (s : list nat) (X : V),
      Denotes cval env phi rho (strLitToConstructor s) X ->
      Denotes cval env phi rho (ELit (LitStr s)) X.

(** ** A term has at most one denotation (`Denotes_functional`, ConLeche/Denotes.lean:L193) *)
Theorem Denotes_functional :
  forall (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
         (rho : nat -> V) (e : Expr) (v w : V),
    Denotes cval env phi rho e v ->
    Denotes cval env phi rho e w ->
    v = w.
Proof.
  intros cval env phi rho e v w Hv.
  revert w.
  induction Hv as
    [ rho i
    | rho u
    | rho n us ci Hfind Hlen
    | rho f a F X Hf IHf Ha IHa
    | rho ty body A F Hty IHty Hbody IHbody
    | rho ty body A B Hty IHty Hbody IHbody
    | rho ty v body Y X Hv IHv Hbody IHbody
    | rho T i e entry P Hproj He IHe
    | rho n X Hn IHn
    | rho s X Hs IHs ];
    intros w Hw; inversion Hw; subst; clear Hw.
  - reflexivity.
  - reflexivity.
  - match goal with
    | [ Hfind2 : Env_find env n = Some ?ci2 |- _ ] =>
      rewrite Hfind in Hfind2; inversion Hfind2; subst; reflexivity
    end.
  - match goal with
    | [ Hf2 : Denotes _ _ _ _ f ?F2, Ha2 : Denotes _ _ _ _ a ?X2 |- _ ] =>
      rewrite (IHf _ Hf2), (IHa _ Ha2); reflexivity
    end.
  - match goal with
    | [ Hty2 : Denotes _ _ _ _ ty ?A2,
        Hbody2 : forall x, x ∈ˢ ?A2 -> Denotes _ _ _ _ body (?F2 x) |- _ ] =>
      pose proof (IHty _ Hty2) as HeqA; subst A2;
      apply lamV_congr; intros x Hx;
      exact (IHbody x Hx _ (Hbody2 x Hx))
    end.
  - match goal with
    | [ Hty2 : Denotes _ _ _ _ ty ?A2,
        Hbody2 : forall x, x ∈ˢ ?A2 -> Denotes _ _ _ _ body (?B2 x) |- _ ] =>
      pose proof (IHty _ Hty2) as HeqA; subst A2;
      apply piV_congr; intros x Hx;
      exact (IHbody x Hx _ (Hbody2 x Hx))
    end.
  - match goal with
    | [ Hv2 : Denotes _ _ _ _ v ?Y2,
        Hbody2 : Denotes _ _ _ (push ?Y2 rho) body w |- _ ] =>
      pose proof (IHv _ Hv2) as HeqY; subst Y2;
      exact (IHbody _ Hbody2)
    end.
  - match goal with
    | [ He2 : Denotes _ _ _ _ e ?P2 |- _ ] =>
      rewrite (IHe _ He2); reflexivity
    end.
  - match goal with
    | [ Hn2 : Denotes _ _ _ _ (natLitToConstructor n) w |- _ ] =>
      exact (IHn _ Hn2)
    end.
  - match goal with
    | [ Hs2 : Denotes _ _ _ _ (strLitToConstructor s) w |- _ ] =>
      exact (IHs _ Hs2)
    end.
Qed.

(** ** A model of the environment `env` in the set theory `V`
    (`Model`, ConLeche/Denotes.lean:L248-L268) *)
Record Model (env : Env) : Type := mkModel {
  model_cval : Name -> (Name -> nat) -> V;
  model_mem :
    forall c : ConstantInfo, In c (env_consts env) ->
    forall (phi : Name -> nat) (rho : nat -> V),
      exists T : V,
        Denotes model_cval env phi rho (cv_type (toConstantVal c)) T /\
        model_cval (ci_name c) phi ∈ˢ T;
  model_false_empty :
    forall (phi : Name -> nat) (rho : nat -> V) (F : V),
      Denotes model_cval env phi rho (EConst falseName []) F ->
      F = empty;
  model_eq_equality :
    forall (u : Level) (phi : Name -> nat) (rho : nat -> V) (E A a b : V),
      Denotes model_cval env phi rho (EConst eqName [u]) E ->
      A ∈ˢ typeU (Level_eval phi u) ->
      a ∈ˢ A ->
      b ∈ˢ A ->
      app (app (app E A) a) b = eqv a b
}.

End DenotesSection.
