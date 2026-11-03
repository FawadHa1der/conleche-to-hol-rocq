(** * Syntax.v: Names, Universe Levels, Kernel Expressions, Declarations, and Environments
    Ported from:
    - ConLeche/Kernel/Name.lean
    - ConLeche/Kernel/Level.lean
    - ConLeche/Kernel/Expr.lean
    - ConLeche/Kernel/ExprOps.lean
    - ConLeche/Kernel/Env.lean
    - ConLeche/Verify/Level.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.

Import ListNotations.
Set Implicit Arguments.

(** ** 1. Hierarchical Names (ConLeche/Kernel/Name.lean) *)

Inductive Name : Type :=
  | NAnon : Name
  | NStr  : Name -> list nat -> Name
  | NNum  : Name -> nat -> Name.

(** Byte equality preserves the entire component, including empty strings. *)
Fixpoint NameComponent_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Nat.eqb x y && NameComponent_eqb xs ys
  | _, _ => false
  end.

Lemma NameComponent_eqb_eq : forall a b, NameComponent_eqb a b = true <-> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys]; simpl; try tauto; try (split; discriminate).
  rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; reflexivity|].
  intro H; inversion H; auto.
Qed.

Lemma NameComponent_eqb_refl : forall a, NameComponent_eqb a a = true.
Proof. intro a; apply NameComponent_eqb_eq; reflexivity. Qed.

Fixpoint Name_eqb (a b : Name) : bool :=
  match a, b with
  | NAnon, NAnon => true
  | NStr p1 s1, NStr p2 s2 => Name_eqb p1 p2 && NameComponent_eqb s1 s2
  | NNum p1 n1, NNum p2 n2 => Name_eqb p1 p2 && Nat.eqb n1 n2
  | _, _ => false
  end.

Theorem Name_eqb_refl : forall a : Name, Name_eqb a a = true.
Proof.
  induction a as [| p IHp s | p IHp n]; simpl; auto.
  - rewrite IHp, NameComponent_eqb_refl. reflexivity.
  - rewrite IHp, Nat.eqb_refl. reflexivity.
Qed.

Theorem Name_eqb_eq : forall a b : Name, Name_eqb a b = true <-> a = b.
Proof.
  induction a as [| p1 IHp1 s1 | p1 IHp1 n1]; intros [| p2 s2 | p2 n2]; simpl; split; intro H; try discriminate; auto.
  - apply andb_true_iff in H as [H1 H2].
    apply IHp1 in H1. apply NameComponent_eqb_eq in H2. subst. reflexivity.
  - inversion H; subst. rewrite Name_eqb_refl, NameComponent_eqb_refl. reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHp1 in H1. apply Nat.eqb_eq in H2. subst. reflexivity.
  - inversion H; subst. rewrite Name_eqb_refl, Nat.eqb_refl. reflexivity.
Qed.

Theorem Name_eqb_neq : forall a b : Name, Name_eqb a b = false <-> a <> b.
Proof.
  intros a b. split; intro H.
  - intro Heq. apply Name_eqb_eq in Heq. congruence.
  - destruct (Name_eqb a b) eqn:E; [| reflexivity].
    apply Name_eqb_eq in E. contradiction.
Qed.

Theorem Name_eq_dec : forall a b : Name, {a = b} + {a <> b}.
Proof.
  intros a b. destruct (Name_eqb a b) eqn:E.
  - left. apply Name_eqb_eq. exact E.
  - right. apply Name_eqb_neq. exact E.
Qed.

Fixpoint Name_mem (n : Name) (ns : list Name) : bool :=
  match ns with
  | [] => false
  | x :: xs => Name_eqb n x || Name_mem n xs
  end.

Fixpoint Name_nodup (ns : list Name) : bool :=
  match ns with
  | [] => true
  | n :: rest => negb (Name_mem n rest) && Name_nodup rest
  end.

(** Pinned names use their actual UTF-8 components, never numeric aliases. *)
Definition falseName : Name := NStr NAnon [70; 97; 108; 115; 101].
Definition falseRecName : Name := NStr falseName [114; 101; 99].
Definition emptyName : Name := NStr NAnon [69; 109; 112; 116; 121].
Definition emptyRecName : Name := NStr emptyName [114; 101; 99].
Definition eqName : Name := NStr NAnon [69; 113].
Definition eqReflName : Name := NStr eqName [114; 101; 102; 108].
Definition eqRecName : Name := NStr eqName [114; 101; 99].
Definition natName : Name := NStr NAnon [78; 97; 116].
Definition natZeroName : Name := NStr natName [122; 101; 114; 111].
Definition natSuccName : Name := NStr natName [115; 117; 99; 99].
Definition natRecName : Name := NStr natName [114; 101; 99].
Definition natDivName : Name := NStr natName [100; 105; 118].
Definition natModName : Name := NStr natName [109; 111; 100].
Definition quotName : Name := NStr NAnon [81; 117; 111; 116].
Definition quotMkName : Name := NStr quotName [109; 107].
Definition quotLiftName : Name := NStr quotName [108; 105; 102; 116].
Definition quotIndName : Name := NStr quotName [105; 110; 100].
Definition quotSoundName : Name := NStr quotName [115; 111; 117; 110; 100].
Definition sorryAxName : Name := NStr NAnon [115; 111; 114; 114; 121; 65; 120].
Definition propextName : Name := NStr NAnon [112; 114; 111; 112; 101; 120; 116].
Definition choiceName : Name := NStr (NStr NAnon [67; 108; 97; 115; 115; 105; 99; 97; 108]) [99; 104; 111; 105; 99; 101].
Definition trustCompilerName : Name := NStr (NStr NAnon [76; 101; 97; 110]) [116; 114; 117; 115; 116; 67; 111; 109; 112; 105; 108; 101; 114].
Definition ofReduceNatName : Name := NStr (NStr NAnon [76; 101; 97; 110]) [111; 102; 82; 101; 100; 117; 99; 101; 78; 97; 116].
Definition ofReduceBoolName : Name := NStr (NStr NAnon [76; 101; 97; 110]) [111; 102; 82; 101; 100; 117; 99; 101; 66; 111; 111; 108].
Definition charName : Name := NStr NAnon [67; 104; 97; 114].
Definition charOfNatName : Name := NStr charName [111; 102; 78; 97; 116].
Definition listName : Name := NStr NAnon [76; 105; 115; 116].
Definition listNilName : Name := NStr listName [110; 105; 108].
Definition listConsName : Name := NStr listName [99; 111; 110; 115].
Definition stringOfListName : Name := NStr (NStr NAnon [83; 116; 114; 105; 110; 103]) [111; 102; 76; 105; 115; 116].
Definition uParamName : Name := NStr NAnon [117].
Definition vParamName : Name := NStr NAnon [118].

Definition reservedBasisNames : list Name :=
  [falseName; falseRecName; emptyName; emptyRecName;
   eqName; eqReflName; eqRecName;
   natName; natZeroName; natSuccName; natRecName;
   quotName; quotMkName; quotLiftName; quotIndName; quotSoundName].

(** ** 2. Universe Levels (ConLeche/Kernel/Level.lean & ConLeche/Verify/Level.lean) *)

Inductive Level : Type :=
  | LZero  : Level
  | LSucc  : Level -> Level
  | LMax   : Level -> Level -> Level
  | LIMax  : Level -> Level -> Level
  | LParam : Name -> Level.

Fixpoint Level_eqb (u v : Level) : bool :=
  match u, v with
  | LZero, LZero => true
  | LSucc u1, LSucc v1 => Level_eqb u1 v1
  | LMax a1 b1, LMax a2 b2 => Level_eqb a1 a2 && Level_eqb b1 b2
  | LIMax a1 b1, LIMax a2 b2 => Level_eqb a1 a2 && Level_eqb b1 b2
  | LParam n1, LParam n2 => Name_eqb n1 n2
  | _, _ => false
  end.

Theorem Level_eqb_refl : forall u : Level, Level_eqb u u = true.
Proof.
  induction u; simpl; auto.
  - rewrite IHu1, IHu2. reflexivity.
  - rewrite IHu1, IHu2. reflexivity.
  - apply Name_eqb_refl.
Qed.

Theorem Level_eqb_eq : forall u v : Level, Level_eqb u v = true <-> u = v.
Proof.
  induction u; intros [| v1 | a2 b2 | a2 b2 | n2]; simpl; split; intro H; try discriminate; auto.
  - apply IHu in H. subst. reflexivity.
  - inversion H; subst. apply Level_eqb_refl.
  - apply andb_true_iff in H as [H1 H2].
    apply IHu1 in H1. apply IHu2 in H2. subst. reflexivity.
  - inversion H; subst. rewrite !Level_eqb_refl. reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHu1 in H1. apply IHu2 in H2. subst. reflexivity.
  - inversion H; subst. rewrite !Level_eqb_refl. reflexivity.
  - apply Name_eqb_eq in H. subst. reflexivity.
  - inversion H; subst. apply Name_eqb_refl.
Qed.

(** Level evaluation into nat *)
Fixpoint Level_eval (phi : Name -> nat) (u : Level) : nat :=
  match u with
  | LZero => 0
  | LSucc l => S (Level_eval phi l)
  | LMax a b => Nat.max (Level_eval phi a) (Level_eval phi b)
  | LIMax a b => imaxNat (Level_eval phi a) (Level_eval phi b)
  | LParam n => phi n
  end.

Fixpoint Level_subst_go (ks : list Name) (vs : list Level) (n : Name) : Level :=
  match ks, vs with
  | k :: ks', v :: vs' => if Name_eqb k n then v else Level_subst_go ks' vs' n
  | _, _ => LZero
  end.

Fixpoint Level_subst (ks : list Name) (vs : list Level) (u : Level) : Level :=
  match u with
  | LZero => LZero
  | LSucc l => LSucc (Level_subst ks vs l)
  | LMax a b => LMax (Level_subst ks vs a) (Level_subst ks vs b)
  | LIMax a b => LIMax (Level_subst ks vs a) (Level_subst ks vs b)
  | LParam n => Level_subst_go ks vs n
  end.

Definition Level_substFn (phi : Name -> nat) (ks : list Name) (vs : list Level) (n : Name) : nat :=
  Level_eval phi (Level_subst_go ks vs n).

Theorem Level_eval_subst : forall (phi : Name -> nat) (ks : list Name) (vs : list Level) (u : Level),
  Level_eval phi (Level_subst ks vs u) = Level_eval (Level_substFn phi ks vs) u.
Proof.
  intros phi ks vs u. induction u; simpl; f_equal; auto.
Qed.

Theorem Level_subst_go_map : forall (ks : list Name) (vs : list Level) (params : list Name) (ls : list Level) (n : Name),
  Level_subst_go ks (map (Level_subst params ls) vs) n =
  Level_subst params ls (Level_subst_go ks vs n).
Proof.
  induction ks as [| k ks' IH]; intros [| v vs'] params ls n; simpl; auto.
  destruct (Name_eqb k n); [reflexivity | apply IH].
Qed.

Theorem Level_substFn_comp : forall (phi : Name -> nat) (params : list Name) (ls : list Level)
    (ks : list Name) (vs : list Level) (n : Name),
  Level_substFn phi ks (map (Level_subst params ls) vs) n =
  Level_substFn (Level_substFn phi params ls) ks vs n.
Proof.
  intros phi params ls ks vs n.
  unfold Level_substFn.
  rewrite Level_subst_go_map, Level_eval_subst.
  reflexivity.
Qed.

Theorem Level_substFn_nil : forall (phi1 phi2 : Name -> nat) (n : Name),
  Level_substFn phi1 [] [] n = Level_substFn phi2 [] [] n.
Proof.
  reflexivity.
Qed.

Theorem Level_substFn_zero_one : forall (phi1 phi2 : Name -> nat) (p : Name) (n : Name),
  Level_substFn phi1 [p] [LZero] n = Level_substFn phi2 [p] [LZero] n.
Proof.
  intros phi1 phi2 p n. unfold Level_substFn. simpl.
  destruct (Name_eqb p n); reflexivity.
Qed.

Fixpoint Level_allParamsDefined (params : list Name) (u : Level) : bool :=
  match u with
  | LZero => true
  | LSucc l => Level_allParamsDefined params l
  | LMax a b | LIMax a b => Level_allParamsDefined params a && Level_allParamsDefined params b
  | LParam n => Name_mem n params
  end.

Fixpoint Level_combining (u v : Level) : Level :=
  match u, v with
  | LZero, r => r
  | l, LZero => l
  | LSucc l, LSucc r => LSucc (Level_combining l r)
  | l, r => LMax l r
  end.

Theorem Level_eval_combining : forall phi u v,
  Level_eval phi (Level_combining u v) = Nat.max (Level_eval phi u) (Level_eval phi v).
Proof.
  intros phi u. induction u; intros v; destruct v; simpl; try lia.
  rewrite IHu. lia.
Qed.

Fixpoint Level_simplify (u : Level) : Level :=
  match u with
  | LZero => LZero
  | LParam n => LParam n
  | LSucc l => LSucc (Level_simplify l)
  | LMax a b => Level_combining (Level_simplify a) (Level_simplify b)
  | LIMax a b =>
    let ls := Level_simplify a in
    let rs := Level_simplify b in
    if Level_eqb ls LZero || Level_eqb ls (LSucc LZero) then rs
    else match rs with
         | LZero => LZero
         | LSucc _ => Level_combining ls rs
         | _ => LIMax ls rs
         end
  end.

Theorem Level_eval_simplify : forall phi u,
  Level_eval phi (Level_simplify u) = Level_eval phi u.
Proof.
  intros phi u. induction u; simpl; auto.
  - rewrite Level_eval_combining, IHu1, IHu2. reflexivity.
  - remember (Level_simplify u1) as ls.
    remember (Level_simplify u2) as rs.
    destruct (Level_eqb ls LZero || Level_eqb ls (LSucc LZero)) eqn:E.
    + apply orb_true_iff in E as [E0 | E1].
      * apply Level_eqb_eq in E0. rewrite E0 in IHu1. simpl in IHu1.
        rewrite <- IHu1, <- IHu2.
        destruct (Level_eval phi rs); simpl; lia.
      * apply Level_eqb_eq in E1. rewrite E1 in IHu1. simpl in IHu1.
        rewrite <- IHu1, <- IHu2.
        destruct (Level_eval phi rs); simpl; lia.
    + destruct rs.
      * rewrite <- IHu2. reflexivity.
      * rewrite Level_eval_combining, IHu1, <- IHu2. reflexivity.
      * simpl. rewrite <- IHu1, <- IHu2. reflexivity.
      * simpl. rewrite <- IHu1, <- IHu2. reflexivity.
      * simpl. rewrite <- IHu1, <- IHu2. reflexivity.
Qed.

Definition Level_isEquiv (u v : Level) : bool :=
  Level_eqb u v || Level_eqb (Level_simplify u) (Level_simplify v).

Theorem Level_isEquiv_sound : forall u v phi,
  Level_isEquiv u v = true -> Level_eval phi u = Level_eval phi v.
Proof.
  intros u v phi H. unfold Level_isEquiv in H.
  apply orb_true_iff in H as [H | H]; apply Level_eqb_eq in H.
  - subst. reflexivity.
  - pose proof (Level_eval_simplify phi u) as H1.
    pose proof (Level_eval_simplify phi v) as H2.
    congruence.
Qed.

Fixpoint Level_isEquivList (us vs : list Level) : bool :=
  match us, vs with
  | [], [] => true
  | u :: us', v :: vs' => Level_isEquiv u v && Level_isEquivList us' vs'
  | _, _ => false
  end.

Theorem Level_isEquivList_sound : forall us vs phi,
  Level_isEquivList us vs = true ->
  map (Level_eval phi) us = map (Level_eval phi) vs.
Proof.
  induction us as [| u us' IH]; intros [| v vs'] phi H; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2].
  f_equal; [apply Level_isEquiv_sound; exact H1 | apply IH; exact H2].
Qed.

Theorem Level_substFn_congr : forall phi ks us vs,
  Level_isEquivList us vs = true ->
  forall n, Level_substFn phi ks us n = Level_substFn phi ks vs n.
Proof.
  intros phi ks. induction ks as [| k ks' IH]; intros [| u us'] [| v vs'] Heq n;
    unfold Level_substFn in *; simpl in *; try discriminate; auto.
  apply andb_true_iff in Heq as [H1 H2].
  destruct (Name_eqb k n).
  - apply Level_isEquiv_sound. exact H1.
  - apply IH. exact H2.
Qed.

(** ** 3. Literals and Kernel Expressions (ConLeche/Kernel/Expr.lean) *)

Inductive Literal : Type :=
  | LitNat : nat -> Literal
  | LitStr : list nat -> Literal.

Inductive Expr : Type :=
  | EBVar   : nat -> Expr
  | EFVar   : nat -> Expr -> Expr
  | ESort   : Level -> Expr
  | EConst  : Name -> list Level -> Expr
  | EApp    : Expr -> Expr -> Expr
  | ELam    : Expr -> Expr -> Expr
  | EForall : Expr -> Expr -> Expr
  | ELet    : Expr -> Expr -> Expr -> Expr
  | ELit    : Literal -> Expr
  | EProj   : Name -> nat -> Expr -> Expr.

(** Constructor encodings of literals (ConLeche/Kernel/CoreDefs.lean & Denotes.lean) *)
Definition natLitToConstructor (n : nat) : Expr :=
  match n with
  | 0 => EConst natZeroName []
  | S k => EApp (EConst natSuccName []) (ELit (LitNat k))
  end.

Fixpoint charListToConstructor (cs : list nat) : Expr :=
  match cs with
  | [] => EApp (EConst listNilName [LZero]) (EConst charName [])
  | c :: rest =>
    EApp
      (EApp
        (EApp (EConst listConsName [LZero]) (EConst charName []))
        (EApp (EConst charOfNatName []) (ELit (LitNat c))))
      (charListToConstructor rest)
  end.

Definition strLitToConstructor (s : list nat) : Expr :=
  EApp (EConst stringOfListName []) (charListToConstructor s).

(** ** 4. Expression Operations: Lifting, Instantiation, Level Substitution, Closure *)

Fixpoint liftN (n k : nat) (e : Expr) : Expr :=
  match e with
  | EBVar i => if Nat.ltb i k then EBVar i else EBVar (i + n)
  | EFVar idx ty => EFVar idx (liftN n k ty)
  | ESort u => ESort u
  | EConst c ls => EConst c ls
  | EApp f a => EApp (liftN n k f) (liftN n k a)
  | ELam ty b => ELam (liftN n k ty) (liftN n (S k) b)
  | EForall ty b => EForall (liftN n k ty) (liftN n (S k) b)
  | ELet ty v b => ELet (liftN n k ty) (liftN n k v) (liftN n (S k) b)
  | ELit l => ELit l
  | EProj s i sub => EProj s i (liftN n k sub)
  end.

Fixpoint inst (e a : Expr) (k : nat) : Expr :=
  match e with
  | EBVar i =>
    if Nat.ltb i k then EBVar i
    else if Nat.eqb i k then liftN k 0 a
    else EBVar (i - 1)
  | EFVar idx ty => EFVar idx (inst ty a k)
  | ESort u => ESort u
  | EConst c ls => EConst c ls
  | EApp f b => EApp (inst f a k) (inst b a k)
  | ELam ty b => ELam (inst ty a k) (inst b a (S k))
  | EForall ty b => EForall (inst ty a k) (inst b a (S k))
  | ELet ty v b => ELet (inst ty a k) (inst v a k) (inst b a (S k))
  | ELit l => ELit l
  | EProj s i sub => EProj s i (inst sub a k)
  end.

Definition inst0 (e a : Expr) : Expr := inst e a 0.

Fixpoint instL (ks : list Name) (us : list Level) (e : Expr) : Expr :=
  match e with
  | EBVar i => EBVar i
  | EFVar idx ty => EFVar idx (instL ks us ty)
  | ESort u => ESort (Level_subst ks us u)
  | EConst c vs => EConst c (map (Level_subst ks us) vs)
  | EApp f a => EApp (instL ks us f) (instL ks us a)
  | ELam ty b => ELam (instL ks us ty) (instL ks us b)
  | EForall ty b => EForall (instL ks us ty) (instL ks us b)
  | ELet ty v b => ELet (instL ks us ty) (instL ks us v) (instL ks us b)
  | ELit l => ELit l
  | EProj s i sub => EProj s i (instL ks us sub)
  end.

(** Closing free variables back to bound variables (ConLeche/Verify/Close.lean) *)
Fixpoint closeN (d k : nat) (e : Expr) : Expr :=
  match e with
  | EBVar i => EBVar i
  | EFVar idx _ => EBVar (k + (d - 1 - idx))
  | ESort u => ESort u
  | EConst c us => EConst c us
  | EApp f a => EApp (closeN d k f) (closeN d k a)
  | ELam ty b => ELam (closeN d k ty) (closeN d (S k) b)
  | EForall ty b => EForall (closeN d k ty) (closeN d (S k) b)
  | ELet ty v b => ELet (closeN d k ty) (closeN d k v) (closeN d (S k) b)
  | ELit l => ELit l
  | EProj s i sub => EProj s i (closeN d k sub)
  end.

(** Syntactic well-formedness guards *)
Fixpoint looseBVarsBounded (k : nat) (e : Expr) : bool :=
  match e with
  | EBVar i => Nat.ltb i k
  | EFVar _ ty => looseBVarsBounded k ty
  | ESort _ => true
  | EConst _ _ => true
  | EApp f a => looseBVarsBounded k f && looseBVarsBounded k a
  | ELam ty b | EForall ty b => looseBVarsBounded k ty && looseBVarsBounded (S k) b
  | ELet ty v b => looseBVarsBounded k ty && looseBVarsBounded k v && looseBVarsBounded (S k) b
  | ELit _ => true
  | EProj _ _ sub => looseBVarsBounded k sub
  end.

Fixpoint hasFvar (e : Expr) : bool :=
  match e with
  | EBVar _ => false
  | EFVar _ _ => true
  | ESort _ => false
  | EConst _ _ => false
  | EApp f a => hasFvar f || hasFvar a
  | ELam ty b | EForall ty b => hasFvar ty || hasFvar b
  | ELet ty v b => hasFvar ty || hasFvar v || hasFvar b
  | ELit _ => false
  | EProj _ _ sub => hasFvar sub
  end.

Theorem closeN_of_no_fvar : forall (e : Expr) (d k : nat),
  hasFvar e = false -> closeN d k e = e.
Proof.
  induction e; intros d k Hnf; simpl in *; auto.
  - discriminate.
  - apply orb_false_iff in Hnf as [H1 H2].
    rewrite (IHe1 d k H1), (IHe2 d k H2). reflexivity.
  - apply orb_false_iff in Hnf as [H1 H2].
    rewrite (IHe1 d k H1), (IHe2 d (S k) H2). reflexivity.
  - apply orb_false_iff in Hnf as [H1 H2].
    rewrite (IHe1 d k H1), (IHe2 d (S k) H2). reflexivity.
  - apply orb_false_iff in Hnf as [H12 H3].
    apply orb_false_iff in H12 as [H1 H2].
    rewrite (IHe1 d k H1), (IHe2 d k H2), (IHe3 d (S k) H3). reflexivity.
  - rewrite (IHe d k Hnf). reflexivity.
Qed.

Fixpoint allLevelParamsDefined (params : list Name) (e : Expr) : bool :=
  match e with
  | EBVar _ => true
  | EFVar _ ty => allLevelParamsDefined params ty
  | ESort u => Level_allParamsDefined params u
  | EConst _ us => forallb (Level_allParamsDefined params) us
  | EApp f a => allLevelParamsDefined params f && allLevelParamsDefined params a
  | ELam ty b | EForall ty b =>
    allLevelParamsDefined params ty && allLevelParamsDefined params b
  | ELet ty v b =>
    allLevelParamsDefined params ty && allLevelParamsDefined params v &&
    allLevelParamsDefined params b
  | ELit _ => true
  | EProj _ _ sub => allLevelParamsDefined params sub
  end.

Fixpoint mkAppN (f : Expr) (args : list Expr) : Expr :=
  match args with
  | [] => f
  | a :: rest => mkAppN (EApp f a) rest
  end.

Fixpoint getAppFn (e : Expr) : Expr :=
  match e with
  | EApp f _ => getAppFn f
  | _ => e
  end.

Fixpoint getAppArgs (e : Expr) : list Expr :=
  match e with
  | EApp f a => getAppArgs f ++ [a]
  | _ => []
  end.

Theorem mkAppN_app : forall (xs ys : list Expr) (f : Expr),
  mkAppN f (xs ++ ys) = mkAppN (mkAppN f xs) ys.
Proof.
  induction xs as [| x xs' IH]; intros ys f; simpl; [reflexivity |].
  apply IH.
Qed.

Theorem mkAppN_getApp : forall e : Expr,
  mkAppN (getAppFn e) (getAppArgs e) = e.
Proof.
  induction e; simpl; auto.
  rewrite mkAppN_app. simpl. rewrite IHe1. reflexivity.
Qed.

Fixpoint hasPis (n : nat) (e : Expr) : bool :=
  match n, e with
  | 0, _ => true
  | S k, EForall _ B => hasPis k B
  | S _, _ => false
  end.

Fixpoint piResidual (e : Expr) (args : list Expr) : option Expr :=
  match args, e with
  | [], _ => Some e
  | a :: rest, EForall _ B => piResidual (inst0 B a) rest
  | _ :: _, _ => None
  end.

Fixpoint piDomains (e : Expr) (args : list Expr) : option (list Expr) :=
  match args, e with
  | [], _ => Some []
  | a :: rest, EForall A B =>
    match piDomains (inst0 B a) rest with
    | Some doms => Some (A :: doms)
    | None => None
    end
  | _ :: _, _ => None
  end.

Fixpoint isSortTele (e : Expr) : bool :=
  match e with
  | ESort _ => true
  | EForall _ B => isSortTele B
  | _ => false
  end.

Theorem isSortTele_instL : forall (ks : list Name) (us : list Level) (e : Expr),
  isSortTele (instL ks us e) = isSortTele e.
Proof.
  intros ks us e. induction e; simpl; auto.
Qed.

Fixpoint list_nat_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && list_nat_eqb xs' ys'
  | _, _ => false
  end.

Theorem list_nat_eqb_refl : forall xs : list nat, list_nat_eqb xs xs = true.
Proof.
  induction xs as [| x xs' IH]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl, IH. reflexivity.
Qed.

Theorem list_nat_eqb_eq : forall xs ys : list nat, list_nat_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys']; simpl; split; intro H; try discriminate; auto.
  - apply andb_true_iff in H as [H1 H2].
    apply Nat.eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. rewrite Nat.eqb_refl, list_nat_eqb_refl. reflexivity.
Qed.

Fixpoint list_Name_eqb (xs ys : list Name) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Name_eqb x y && list_Name_eqb xs' ys'
  | _, _ => false
  end.

Theorem list_Name_eqb_refl : forall xs : list Name, list_Name_eqb xs xs = true.
Proof.
  induction xs as [| x xs' IH]; simpl; [reflexivity |].
  rewrite Name_eqb_refl, IH. reflexivity.
Qed.

Theorem list_Name_eqb_eq : forall xs ys : list Name, list_Name_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys']; simpl; split; intro H; try discriminate; auto.
  - apply andb_true_iff in H as [H1 H2].
    apply Name_eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. rewrite Name_eqb_refl, list_Name_eqb_refl. reflexivity.
Qed.

Fixpoint mkPis (ctx : list Expr) (b : Expr) : Expr :=
  match ctx with
  | [] => b
  | A :: rest => mkPis rest (EForall A b)
  end.

Fixpoint mkLams (ctx : list Expr) (b : Expr) : Expr :=
  match ctx with
  | [] => b
  | A :: rest => mkLams rest (ELam A b)
  end.

(** ** 5. Global Environment and Declarations (ConLeche/Kernel/Env.lean) *)

Inductive CheckMode : Type :=
  | ModeVerified
  | ModeTrusted
  | ModeVerifiedEager
  | ModeTrustedEager.

Definition verifiedChecks (m : CheckMode) : bool :=
  match m with
  | ModeTrusted | ModeTrustedEager => false
  | _ => true
  end.

Definition isVerified (m : CheckMode) : bool :=
  match m with
  | ModeVerified => true
  | _ => false
  end.

Record ConstantVal : Type := mkConstantVal {
  cv_name : Name;
  cv_lparams : list Name;
  cv_type : Expr
}.

Inductive ReducibilityHint : Type :=
  | HintOpaque
  | HintAbbrev
  | HintRegular (height : nat).

Inductive BasisKind : Type :=
  | BasisEq
  | BasisNat
  | BasisEmpty
  | BasisFalse
  | BasisQuot.

Record IndCaps : Type := mkIndCapsAll {
  caps_eta : bool;
  caps_etaCtor : Name;
  caps_etaParams : nat;
  caps_etaFields : nat;
  caps_unitlike : bool;
  caps_unitParams : nat;
  caps_ruleK : bool;
  (** [None] is upstream PropWhen.never; [Some ps] is ifAllZero ps. *)
  caps_sortZ : option (list Name);
  caps_all : list Name;
  caps_nparams : nat;
  caps_ctors : list Name
}.

(** Compatibility constructor for existing records with upstream defaults. *)
Definition mkIndCaps eta etaCtor etaParams etaFields unitlike unitParams ruleK :=
  mkIndCapsAll eta etaCtor etaParams etaFields unitlike unitParams ruleK (Some []) [] 0 [].

Record ProjEntry : Type := mkProjEntry {
  pe_structName : Name;
  pe_idx : nat;
  pe_levelParams : list Name;
  pe_numParams : nat;
  pe_ctor : Name;
  pe_numFields : nat;
  pe_body : Expr;
  pe_fieldSort : Level;
  pe_structSort : Level
}.

Record ProjTable : Type := mkProjTable {
  pt_structName : Name;
  pt_levelParams : list Name;
  pt_numParams : nat;
  pt_ctor : Name;
  pt_numFields : nat;
  pt_structSort : Level;
  pt_bodies : list Expr;
  pt_guards : list Level
}.

Definition ProjTable_entry (tbl : ProjTable) (i : nat) : ProjEntry :=
  mkProjEntry
    (pt_structName tbl)
    i
    (pt_levelParams tbl)
    (pt_numParams tbl)
    (pt_ctor tbl)
    (pt_numFields tbl)
    (nth i (pt_bodies tbl) (ESort LZero))
    (nth i (pt_guards tbl) LZero)
    (pt_structSort tbl).

Inductive RecRuleFire : Type :=
  | FirePlain
  | FireNested (lvls : list Level) (pins : list Expr).

Record RecRule : Type := mkRecRule {
  rr_ctor : Name;
  rr_nfields : nat;
  rr_ctorParams : nat;
  rr_fire : RecRuleFire;
  rr_rhs : Expr;
  rr_k : bool;
  rr_eta : bool
}.

Inductive ConstantInfo : Type :=
  | CIAxiom (val : ConstantVal)
  | CIDefn  (val : ConstantVal) (value : Expr) (hint : ReducibilityHint)
  | CIThm   (val : ConstantVal)
  | CIInd   (val : ConstantVal) (caps : IndCaps)
  | CICtor  (val : ConstantVal) (numParams numFields : nat)
  | CIRec   (val : ConstantVal) (majorIdx rulePrefix : nat) (rules : list RecRule).

Definition toConstantVal (ci : ConstantInfo) : ConstantVal :=
  match ci with
  | CIAxiom v | CIDefn v _ _ | CIThm v | CIInd v _ | CICtor v _ _ | CIRec v _ _ _ => v
  end.

Definition ci_name (ci : ConstantInfo) : Name :=
  cv_name (toConstantVal ci).

Inductive QuotKind : Type :=
  | QType | QCtor | QLift | QInd | QSound.

Inductive Declaration : Type :=
  | DeclAxiom  (val : ConstantVal)
  | DeclDefn   (val : ConstantVal) (value : Expr) (hint : ReducibilityHint)
  | DeclThm    (val : ConstantVal) (value : Expr)
  | DeclOpaque (val : ConstantVal) (value : Expr)
  | DeclBasis  (kind : BasisKind)
  | DeclInd    (block : list ConstantInfo) (numParams : nat)
  | DeclQuot   (kind : QuotKind) (val : ConstantVal).

Definition decl_names (d : Declaration) : list Name :=
  match d with
  | DeclAxiom cv | DeclDefn cv _ _ | DeclThm cv _ | DeclOpaque cv _ => [cv_name cv]
  | DeclQuot _ cv => [cv_name cv]
  | DeclInd block _ => map ci_name block
  | DeclBasis _ => []
  end.

Record NatOpPinSet : Type := mkNatOpPinSet {
  pin_toolchain : nat;
  pin_div : Expr;
  pin_mod : Expr
}.

Record Env : Type := mkEnv {
  env_consts : list ConstantInfo;
  env_tables : list ProjTable
}.

Definition Env_empty : Env := mkEnv [] [].

Fixpoint find_const (cs : list ConstantInfo) (n : Name) : option ConstantInfo :=
  match cs with
  | [] => None
  | c :: rest => if Name_eqb (ci_name c) n then Some c else find_const rest n
  end.

Definition Env_find (env : Env) (n : Name) : option ConstantInfo :=
  find_const (env_consts env) n.

Fixpoint find_table (ts : list ProjTable) (T : Name) : option ProjTable :=
  match ts with
  | [] => None
  | t :: rest => if Name_eqb (pt_structName t) T then Some t else find_table rest T
  end.

Definition Env_findTable (env : Env) (T : Name) : option ProjTable :=
  match Env_find env T with
  | Some _ => find_table (env_tables env) T
  | None => None
  end.

Definition Env_findProj (env : Env) (T : Name) (i : nat) : option ProjEntry :=
  match Env_findTable env T with
  | Some tbl => if Nat.ltb i (pt_numFields tbl) then Some (ProjTable_entry tbl i) else None
  | None => None
  end.

Theorem find_const_In : forall cs n ci,
  find_const cs n = Some ci -> In ci cs /\ ci_name ci = n.
Proof.
  induction cs as [| c rest IH]; intros n ci H; simpl in H; [discriminate |].
  destruct (Name_eqb (ci_name c) n) eqn:E.
  - inversion H; subst. apply Name_eqb_eq in E. split; [left; reflexivity | exact E].
  - apply IH in H as [HIn Hname]. split; [right; exact HIn | exact Hname].
Qed.

Theorem Env_find_In : forall env n ci,
  Env_find env n = Some ci -> In ci (env_consts env) /\ ci_name ci = n.
Proof.
  intros env n ci H. apply find_const_In. exact H.
Qed.
