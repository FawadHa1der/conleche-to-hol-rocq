(** * SetTheory.v: Axiomatic Set Theory and Set-Theoretic Model Operations
    Ported from:
    - ConLeche/SetTheory/Core.lean
    - ConLeche/SetTheory/Basic.lean
    - ConLeche/SetModel/Ops.lean
    - whitepaper/Fragment/Lib.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.

Set Implicit Arguments.

(** ** 1. Axiomatic Core: ZF- plus an omega-chain of Grothendieck universes *)

Definition Equinumerous {V : Type} (mem : V -> V -> Prop) (y u : V) : Prop :=
  exists f : V -> V,
    (forall z, mem z y -> mem (f z) u) /\
    (forall z z', mem z y -> mem z' y -> f z = f z' -> z = z') /\
    (forall w, mem w u -> exists z, mem z y /\ f z = w).

Definition IsTGUniverse {V : Type} (mem : V -> V -> Prop) (u : V) : Prop :=
  (forall y z, mem y u -> mem z y -> mem z u) /\
  (forall y z, mem y u -> (forall w, mem w z -> mem w y) -> mem z u) /\
  (forall y, mem y u -> exists p, mem p u /\ forall z, (forall w, mem w z -> mem w y) -> mem z p) /\
  (forall y, (forall w, mem w y -> mem w u) -> Equinumerous mem y u \/ mem y u).

Class SetTheory (V : Type) := {
  (** Classical meta-logic for the set model *)
  classic_em : forall P : Prop, P \/ ~ P;

  (** Core ZF- + Grothendieck universe chain primitives (ConLeche/SetTheory/Core.lean) *)
  Mem : V -> V -> Prop;
  ext : forall x y : V, (forall z, Mem z x <-> Mem z y) -> x = y;
  upair : V -> V -> V;
  mem_upair : forall z a b : V, Mem z (upair a b) <-> z = a \/ z = b;
  sUnion : V -> V;
  mem_sUnion : forall z x : V, Mem z (sUnion x) <-> exists y, Mem y x /\ Mem z y;
  power : V -> V;
  mem_power : forall z x : V, Mem z (power x) <-> forall w, Mem w z -> Mem w x;
  regularity : forall x : V, (exists y, Mem y x) -> exists y, Mem y x /\ ~ exists z, Mem z y /\ Mem z x;
  image : (V -> V) -> V -> V;
  mem_image : forall (f : V -> V) (a z : V), Mem z (image f a) <-> exists w, Mem w a /\ z = f w;
  univChain : nat -> V;
  univChain_mem : forall n : nat, Mem (univChain n) (univChain (S n));
  univChain_tg : forall n : nat, IsTGUniverse Mem (univChain n);

  (** Derived operators and laws (ConLeche/SetTheory/Basic.lean & whitepaper/Fragment/Lib.lean) *)
  sep : V -> (V -> Prop) -> V;
  mem_sep : forall (A : V) (P : V -> Prop) (z : V), Mem z (sep A P) <-> Mem z A /\ P z;
  pt : V;
  sfst : V -> V;
  ssnd : V -> V;
  kpair : V -> V -> V;
  sfst_kpair : forall a b : V, sfst (kpair a b) = a;
  ssnd_kpair : forall a b : V, ssnd (kpair a b) = b;
  univ : nat -> V;
  mem_univ_zero : forall T : V, Mem T (univ 0) <-> forall z, Mem z T -> z = pt;
  univ_mem_succ : forall n : nat, Mem (univ n) (univ (S n));
  univ_mono : forall {m n : nat} {x : V}, m <= n -> Mem x (univ m) -> Mem x (univ n);
  graph : (V -> V) -> V -> V;
  piSet : V -> (V -> V) -> V;
  app : V -> V -> V;
  app_pt : forall a : V, app pt a = pt;
  app_graph : forall {F : V -> V} {A a : V}, Mem a A -> app (graph F A) a = F a;
  graph_ne_pt : forall {F : V -> V} {A : V}, graph F A <> pt;
  graph_congr : forall {F F' : V -> V} {A : V},
    (forall x, Mem x A -> F x = F' x) -> graph F A = graph F' A;
  piSet_congr : forall {A : V} {B B' : V -> V},
    (forall x, Mem x A -> B x = B' x) -> piSet A B = piSet A B';
  graph_mem_piSet : forall {A : V} {F B : V -> V},
    (forall x, Mem x A -> Mem (F x) (B x)) -> Mem (graph F A) (piSet A B);
  app_mem_piSet : forall {A f a : V} {B : V -> V},
    Mem f (piSet A B) -> Mem a A -> Mem (app f a) (B a);
  graph_app_eq : forall {A f : V} {B : V -> V},
    Mem f (piSet A B) -> graph (fun x => app f x) A = f;
  piSet_dom_unique : forall {A A' f : V} {B B' : V -> V},
    Mem f (piSet A B) -> Mem f (piSet A' B') -> A = A';
  piSet_mem_univ : forall {n : nat} {A : V} {B : V -> V},
    n <> 0 -> Mem A (univ n) -> (forall x, Mem x A -> Mem (B x) (univ n)) -> Mem (piSet A B) (univ n);
  sep_mem_univ : forall {n : nat} {A : V} {P : V -> Prop},
    Mem A (univ n) -> Mem (sep A P) (univ n);
  pt_not_mem_univ_zero : ~ Mem pt (univ 0);
  pt_subsingleton : forall {x y : V}, Mem x pt -> Mem y pt -> x = y;
  graph_not_mem_pt : forall {F : V -> V} {A : V}, ~ Mem (graph F A) pt
}.

Infix "∈ˢ" := Mem (at level 50).

Section SetTheoryDerived.

Context {V : Type} `{ST : SetTheory V}.

(** ** 2. Subsets, Binary Union, Conditional Set (iteV), Empty, Unit, Truth Values, Equality *)

Definition Subset (x y : V) : Prop := forall z, z ∈ˢ x -> z ∈ˢ y.
Infix "⊆ˢ" := Subset (at level 50).

Theorem Subset_refl : forall x : V, x ⊆ˢ x.
Proof. unfold Subset; auto. Qed.

Theorem Subset_trans : forall {x y z : V}, x ⊆ˢ y -> y ⊆ˢ z -> x ⊆ˢ z.
Proof. unfold Subset; auto. Qed.

Theorem Subset_antisymm : forall {x y : V}, x ⊆ˢ y -> y ⊆ˢ x -> x = y.
Proof.
  intros x y H1 H2. apply ext. intro z; split; [apply H1 | apply H2].
Qed.

Theorem mem_power_iff_subset : forall z x : V, z ∈ˢ power x <-> z ⊆ˢ x.
Proof. intros z x. apply mem_power. Qed.

(** Binary union derived from sUnion and upair *)
Definition bUnion (A B : V) : V := sUnion (upair A B).

Theorem mem_bUnion : forall z A B : V, z ∈ˢ bUnion A B <-> z ∈ˢ A \/ z ∈ˢ B.
Proof.
  intros z A B. unfold bUnion. rewrite mem_sUnion. split.
  - intros [y [Hy Hz]]. rewrite mem_upair in Hy.
    destruct Hy as [-> | ->]; [left | right]; exact Hz.
  - intros [Hz | Hz].
    + exists A. rewrite mem_upair. split; [left; reflexivity | exact Hz].
    + exists B. rewrite mem_upair. split; [right; reflexivity | exact Hz].
Qed.

(** Proposition-conditional set selection derived purely from bUnion and sep *)
Definition iteV (P : Prop) (X Y : V) : V :=
  bUnion (sep X (fun _ => P)) (sep Y (fun _ => ~ P)).

Theorem mem_iteV : forall (P : Prop) (X Y z : V),
  z ∈ˢ iteV P X Y <-> (z ∈ˢ X /\ P) \/ (z ∈ˢ Y /\ ~ P).
Proof.
  intros P X Y z. unfold iteV. rewrite mem_bUnion, !mem_sep. reflexivity.
Qed.

Theorem iteV_true : forall {P : Prop} (X Y : V), P -> iteV P X Y = X.
Proof.
  intros P X Y HP. apply ext. intro z. rewrite mem_iteV. tauto.
Qed.

Theorem iteV_false : forall {P : Prop} (X Y : V), ~ P -> iteV P X Y = Y.
Proof.
  intros P X Y HnP. apply ext. intro z. rewrite mem_iteV. tauto.
Qed.

Theorem iteV_congr : forall {P Q : Prop} {X X' Y Y' : V},
  (P <-> Q) -> (P -> X = X') -> (~ P -> Y = Y') -> iteV P X Y = iteV Q X' Y'.
Proof.
  intros P Q X X' Y Y' HPQ HX HY.
  destruct (classic_em P) as [HP | HnP].
  - assert (HQ : Q) by tauto.
    rewrite (iteV_true X Y HP), (iteV_true X' Y' HQ). exact (HX HP).
  - assert (HnQ : ~ Q) by tauto.
    rewrite (iteV_false X Y HnP), (iteV_false X' Y' HnQ). exact (HY HnP).
Qed.

(** The singleton {pt} *)
Definition unitSet : V := upair pt pt.

Theorem mem_unitSet_iff : forall z : V, z ∈ˢ unitSet <-> z = pt.
Proof.
  intro z. unfold unitSet. rewrite mem_upair. tauto.
Qed.

Theorem pt_mem_unitSet : pt ∈ˢ unitSet.
Proof. apply mem_unitSet_iff. reflexivity. Qed.

Theorem unitSet_mem_univ_zero : unitSet ∈ˢ univ 0.
Proof.
  apply mem_univ_zero. intros z Hz. apply mem_unitSet_iff in Hz. exact Hz.
Qed.

(** The truth value of a proposition P: {pt} if P holds, empty if not *)
Definition truthVal (P : Prop) : V := sep unitSet (fun _ => P).

Theorem mem_truthVal : forall (P : Prop) (z : V), z ∈ˢ truthVal P <-> z = pt /\ P.
Proof.
  intros P z. unfold truthVal. rewrite mem_sep, mem_unitSet_iff. reflexivity.
Qed.

Theorem pt_mem_truthVal : forall {P : Prop}, P -> pt ∈ˢ truthVal P.
Proof.
  intros P HP. apply mem_truthVal. split; [reflexivity | exact HP].
Qed.

Theorem of_mem_truthVal : forall {P : Prop} {z : V}, z ∈ˢ truthVal P -> P.
Proof.
  intros P z Hz. apply mem_truthVal in Hz. exact (proj2 Hz).
Qed.

Theorem eq_pt_of_mem_truthVal : forall {P : Prop} {z : V}, z ∈ˢ truthVal P -> z = pt.
Proof.
  intros P z Hz. apply mem_truthVal in Hz. exact (proj1 Hz).
Qed.

Theorem truthVal_mem_univ_zero : forall P : Prop, truthVal P ∈ˢ univ 0.
Proof.
  intro P. apply mem_univ_zero. intros z Hz. exact (eq_pt_of_mem_truthVal Hz).
Qed.

Theorem truthVal_congr : forall {P Q : Prop}, (P <-> Q) -> truthVal P = truthVal Q.
Proof.
  intros P Q HPQ. apply ext. intro z.
  rewrite !mem_truthVal. tauto.
Qed.

(** The empty set *)
Definition empty : V := truthVal False.

Theorem not_mem_empty : forall {z : V}, ~ (z ∈ˢ empty).
Proof.
  intros z Hz. unfold empty in Hz. apply of_mem_truthVal in Hz. exact Hz.
Qed.

Theorem empty_mem_univ : forall n : nat, empty ∈ˢ univ n.
Proof.
  intro n. apply (univ_mono (Nat.le_0_l n)).
  unfold empty. apply truthVal_mem_univ_zero.
Qed.

Theorem pt_ne_empty : pt <> empty.
Proof.
  intro Heq. apply pt_not_mem_univ_zero.
  rewrite Heq. apply empty_mem_univ.
Qed.

Theorem unitSet_ne_empty : unitSet <> empty.
Proof.
  intro Heq. assert (Hpt : pt ∈ˢ unitSet) by apply pt_mem_unitSet.
  rewrite Heq in Hpt. apply (not_mem_empty Hpt).
Qed.

(** Set equality truth value *)
Definition eqv (a b : V) : V := truthVal (a = b).

Theorem mem_eqv_iff : forall z a b : V, z ∈ˢ eqv a b <-> z = pt /\ a = b.
Proof. intros z a b. unfold eqv. apply mem_truthVal. Qed.

Theorem pt_mem_eqv_refl : forall a : V, pt ∈ˢ eqv a a.
Proof. intro a. apply pt_mem_truthVal. reflexivity. Qed.

Theorem eq_of_mem_eqv : forall {z a b : V}, z ∈ˢ eqv a b -> a = b.
Proof. intros z a b Hz. unfold eqv in Hz. exact (of_mem_truthVal Hz). Qed.

Theorem eqv_mem_univ_zero : forall a b : V, eqv a b ∈ˢ univ 0.
Proof. intros a b. unfold eqv. apply truthVal_mem_univ_zero. Qed.

(** Component i of a right-nested pair chain *)
Fixpoint field (i : nat) (p : V) : V :=
  match i with
  | 0 => sfst p
  | S j => field j (ssnd p)
  end.

Theorem eq_pt_of_mem_univ_zero : forall {T x : V}, T ∈ˢ univ 0 -> x ∈ˢ T -> x = pt.
Proof.
  intros T x HT Hx. apply (proj1 (mem_univ_zero T) HT x Hx).
Qed.

Theorem eq_unitSet_of_mem_univ_zero : forall {T x : V}, T ∈ˢ univ 0 -> x ∈ˢ T -> T = unitSet.
Proof.
  intros T x HT Hx. apply ext. intro z; split; intro Hz.
  - apply mem_unitSet_iff. exact (eq_pt_of_mem_univ_zero HT Hz).
  - apply mem_unitSet_iff in Hz. subst z.
    pose proof (eq_pt_of_mem_univ_zero HT Hx) as Heq. subst x. exact Hx.
Qed.

Theorem ne_pt_of_mem_piSet : forall {A f : V} {B : V -> V}, f ∈ˢ piSet A B -> f <> pt.
Proof.
  intros A f B Hf. rewrite <- (graph_app_eq Hf). apply graph_ne_pt.
Qed.

(** ** 3. Strict Sets, Types, and Universes of Types (typeU) *)

Definition Strict (X : V) : Prop := X <> pt /\ ~ (pt ∈ˢ X).

Definition IsTy (X : V) : Prop := X ∈ˢ univ 0 \/ Strict X.

Definition typeU (n : nat) : V :=
  match n with
  | 0 => univ 0
  | S _ => sep (univ n) IsTy
  end.

Theorem ne_pt_of_mem_univ_zero : forall {T : V}, T ∈ˢ univ 0 -> T <> pt.
Proof.
  intros T HT Heq. subst T. exact (pt_not_mem_univ_zero HT).
Qed.

Theorem IsTy_ne_pt : forall {T : V}, IsTy T -> T <> pt.
Proof.
  intros T [HT | [Hne _]].
  - exact (ne_pt_of_mem_univ_zero HT).
  - exact Hne.
Qed.

Theorem ne_pt_of_mem_strict : forall {T x : V}, Strict T -> x ∈ˢ T -> x <> pt.
Proof.
  intros T x [_ Hnpt] Hx Heq. subst x. exact (Hnpt Hx).
Qed.

Theorem IsTy_eq_of_ne_pt : forall {T x y : V},
  IsTy T -> x ∈ˢ T -> y ∈ˢ T -> (x <> pt -> y <> pt -> x = y) -> x = y.
Proof.
  intros T x y [HT | Hstrict] Hx Hy Himp.
  - rewrite (eq_pt_of_mem_univ_zero HT Hx), (eq_pt_of_mem_univ_zero HT Hy). reflexivity.
  - apply Himp; [exact (ne_pt_of_mem_strict Hstrict Hx) | exact (ne_pt_of_mem_strict Hstrict Hy)].
Qed.

Theorem exists_mem_pt : exists z : V, z ∈ˢ pt.
Proof.
  destruct (classic_em (exists z : V, z ∈ˢ pt)) as [H | H]; [exact H |].
  exfalso. apply pt_ne_empty. apply ext. intro z; split; intro Hz.
  - exfalso. apply H. exists z. exact Hz.
  - exfalso. exact (not_mem_empty Hz).
Qed.

Theorem ne_pt_of_two : forall {X a b : V}, a ∈ˢ X -> b ∈ˢ X -> a <> b -> X <> pt.
Proof.
  intros X a b Ha Hb Hab Heq. subst X. apply Hab. exact (pt_subsingleton Ha Hb).
Qed.

Theorem univ_zero_ne_pt : univ 0 <> pt.
Proof.
  apply (ne_pt_of_two (a := unitSet) (b := empty)).
  - exact unitSet_mem_univ_zero.
  - exact (empty_mem_univ 0).
  - exact unitSet_ne_empty.
Qed.

Theorem strict_univ_zero : Strict (univ 0).
Proof.
  split; [exact univ_zero_ne_pt | exact pt_not_mem_univ_zero].
Qed.

Theorem strict_empty : Strict empty.
Proof.
  split.
  - intro Heq. apply pt_ne_empty. symmetry. exact Heq.
  - exact (@not_mem_empty pt).
Qed.

Theorem strict_piSet : forall (A : V) (B : V -> V), Strict (piSet A B).
Proof.
  intros A B. split.
  - intro Heq. destruct exists_mem_pt as [z Hz].
    assert (Hz' : z ∈ˢ piSet A B) by (rewrite Heq; exact Hz).
    pose proof (graph_app_eq Hz') as Hgr.
    rewrite <- Hgr in Hz. exact (graph_not_mem_pt Hz).
  - intro Hpt. apply (@graph_ne_pt _ _ (fun x => app pt x) A).
    exact (graph_app_eq Hpt).
Qed.

Theorem mem_typeU_zero : forall T : V, T ∈ˢ typeU 0 <-> T ∈ˢ univ 0.
Proof. intro T. simpl. tauto. Qed.

Theorem mem_typeU_pos : forall {n : nat} {T : V},
  n <> 0 -> (T ∈ˢ typeU n <-> T ∈ˢ univ n /\ IsTy T).
Proof.
  intros [| n] T Hn; [contradiction |].
  simpl. apply mem_sep.
Qed.

Theorem mem_univ_of_mem_typeU : forall {n : nat} {T : V}, T ∈ˢ typeU n -> T ∈ˢ univ n.
Proof.
  intros [| n] T HT.
  - exact HT.
  - simpl in HT. apply mem_sep in HT. exact (proj1 HT).
Qed.

Theorem IsTy_of_mem_typeU : forall {n : nat} {T : V}, T ∈ˢ typeU n -> IsTy T.
Proof.
  intros [| n] T HT.
  - left. exact HT.
  - simpl in HT. apply mem_sep in HT. exact (proj2 HT).
Qed.

Theorem strict_typeU : forall n : nat, Strict (typeU n).
Proof.
  intros [| n].
  - simpl. exact strict_univ_zero.
  - split.
    + assert (H1 : empty ∈ˢ typeU (S n)).
      { apply mem_typeU_pos; [ lia |]. split.
        - apply empty_mem_univ.
        - right. exact strict_empty. }
      assert (H2 : univ 0 ∈ˢ typeU (S n)).
      { apply mem_typeU_pos; [ lia |]. split.
        - apply (univ_mono (m := 1)); [ lia |]. apply univ_mem_succ.
        - right. exact strict_univ_zero. }
      apply (ne_pt_of_two H1 H2).
      intro Heq. assert (Hu : unitSet ∈ˢ univ 0) by exact unitSet_mem_univ_zero.
      rewrite <- Heq in Hu. exact (not_mem_empty Hu).
    + intro Hpt. apply mem_typeU_pos in Hpt; [| lia ].
      destruct Hpt as [_ Hty]. exact (IsTy_ne_pt Hty eq_refl).
Qed.

Theorem IsTy_typeU : forall n : nat, IsTy (typeU n).
Proof. intro n. right. apply strict_typeU. Qed.

Theorem typeU_mem_typeU_succ : forall n : nat, typeU n ∈ˢ typeU (S n).
Proof.
  intro n. apply mem_typeU_pos; [ lia |].
  split; [| apply IsTy_typeU ].
  destruct n as [| m].
  - simpl. apply univ_mem_succ.
  - simpl. apply sep_mem_univ. apply univ_mem_succ.
Qed.

(** ** 4. Two-Regime Function Space and Abstraction (piR / lamR and piV / lamV) *)

Definition piR (p : bool) (A : V) (B : V -> V) : V :=
  if p then truthVal (forall x, x ∈ˢ A -> exists y, y ∈ˢ B x) else piSet A B.

Definition lamR (p : bool) (A : V) (F : V -> V) : V :=
  if p then pt else graph F A.

Theorem piR_congr : forall (p : bool) {A : V} {B B' : V -> V},
  (forall x, x ∈ˢ A -> B x = B' x) -> piR p A B = piR p A B'.
Proof.
  intros [|] A B B' H.
  - simpl. apply truthVal_congr. split; intros Hall x Hx.
    + rewrite <- (H x Hx). exact (Hall x Hx).
    + rewrite (H x Hx). exact (Hall x Hx).
  - simpl. apply piSet_congr. exact H.
Qed.

Theorem lamR_congr : forall (p : bool) {A : V} {F F' : V -> V},
  (forall x, x ∈ˢ A -> F x = F' x) -> lamR p A F = lamR p A F'.
Proof.
  intros [|] A F F' H.
  - reflexivity.
  - simpl. apply graph_congr. exact H.
Qed.

Theorem lamR_mem : forall (p : bool) {A : V} {F B : V -> V},
  (forall x, x ∈ˢ A -> F x ∈ˢ B x) -> lamR p A F ∈ˢ piR p A B.
Proof.
  intros [|] A F B HF.
  - simpl. apply pt_mem_truthVal. intros x Hx. exists (F x). exact (HF x Hx).
  - simpl. apply graph_mem_piSet. exact HF.
Qed.

Theorem eq_pt_of_mem_piR_true : forall {A f : V} {B : V -> V},
  f ∈ˢ piR true A B -> f = pt.
Proof.
  intros A f B Hf. simpl in Hf. exact (eq_pt_of_mem_truthVal Hf).
Qed.

Theorem app_mem_piR : forall {p : bool} {A f a : V} {B : V -> V},
  f ∈ˢ piR p A B -> a ∈ˢ A ->
  (p = true -> forall x, x ∈ˢ A -> B x ∈ˢ univ 0) ->
  app f a ∈ˢ B a.
Proof.
  intros [|] A f a B Hf Ha HB0.
  - assert (Hfp : f = pt) by exact (eq_pt_of_mem_piR_true Hf).
    simpl in Hf. apply of_mem_truthVal in Hf.
    destruct (Hf a Ha) as [y Hy].
    rewrite Hfp, app_pt.
    pose proof (HB0 eq_refl a Ha) as HBa0.
    pose proof (eq_pt_of_mem_univ_zero HBa0 Hy) as Hypt.
    subst y. exact Hy.
  - simpl in Hf. exact (app_mem_piSet Hf Ha).
Qed.

Theorem piR_dom_unique : forall {A A' f : V} {B B' : V -> V},
  f ∈ˢ piR false A B -> f ∈ˢ piR false A' B' -> A = A'.
Proof.
  intros A A' f B B' H1 H2. simpl in H1, H2. exact (piSet_dom_unique H1 H2).
Qed.

Theorem IsTy_piR : forall (p : bool) (A : V) (B : V -> V), IsTy (piR p A B).
Proof.
  intros [|] A B.
  - left. simpl. apply truthVal_mem_univ_zero.
  - right. simpl. apply strict_piSet.
Qed.

(** Value-read regimes: piV and lamV *)
Definition isPropFibres (A : V) (B : V -> V) : Prop :=
  forall x, x ∈ˢ A -> B x ∈ˢ univ 0.

Definition isPtBody (A : V) (F : V -> V) : Prop :=
  forall x, x ∈ˢ A -> F x = pt.

Definition piV (A : V) (B : V -> V) : V :=
  iteV (isPropFibres A B) (piR true A B) (piR false A B).

Definition lamV (A : V) (F : V -> V) : V :=
  iteV (isPtBody A F) (lamR true A F) (lamR false A F).

Theorem piV_true : forall {A : V} {B : V -> V},
  isPropFibres A B -> piV A B = piR true A B.
Proof. intros A B H. unfold piV. apply iteV_true. exact H. Qed.

Theorem piV_false : forall {A : V} {B : V -> V},
  ~ isPropFibres A B -> piV A B = piR false A B.
Proof. intros A B H. unfold piV. apply iteV_false. exact H. Qed.

Theorem lamV_true : forall {A : V} {F : V -> V},
  isPtBody A F -> lamV A F = pt.
Proof. intros A F H. unfold lamV. apply iteV_true. exact H. Qed.

Theorem lamV_false : forall {A : V} {F : V -> V},
  ~ isPtBody A F -> lamV A F = graph F A.
Proof. intros A F H. unfold lamV. apply iteV_false. exact H. Qed.

Theorem piV_congr : forall {A : V} {B B' : V -> V},
  (forall x, x ∈ˢ A -> B x = B' x) -> piV A B = piV A B'.
Proof.
  intros A B B' H. unfold piV. apply iteV_congr.
  - unfold isPropFibres. split; intros Hall x Hx.
    + rewrite <- (H x Hx). exact (Hall x Hx).
    + rewrite (H x Hx). exact (Hall x Hx).
  - intros _. apply piR_congr. exact H.
  - intros _. apply piR_congr. exact H.
Qed.

Theorem lamV_congr : forall {A : V} {F F' : V -> V},
  (forall x, x ∈ˢ A -> F x = F' x) -> lamV A F = lamV A F'.
Proof.
  intros A F F' H. unfold lamV. apply iteV_congr.
  - unfold isPtBody. split; intros Hall x Hx.
    + rewrite <- (H x Hx). exact (Hall x Hx).
    + rewrite (H x Hx). exact (Hall x Hx).
  - reflexivity.
  - intros _. apply lamR_congr. exact H.
Qed.

(** Beta reduction in the value-read regime *)
Theorem app_lamV : forall (F : V -> V) {A a : V},
  a ∈ˢ A -> app (lamV A F) a = F a.
Proof.
  intros F A a Ha.
  destruct (classic_em (isPtBody A F)) as [Hpt | Hnpt].
  - rewrite (lamV_true Hpt), app_pt. symmetry. exact (Hpt a Ha).
  - rewrite (lamV_false Hnpt). apply app_graph. exact Ha.
Qed.

Theorem lamV_eq_pt : forall {A : V} {F : V -> V},
  (forall x, x ∈ˢ A -> F x = pt) -> lamV A F = pt.
Proof. intros A F H. apply lamV_true. exact H. Qed.

Theorem lamV_eq_graph : forall {A : V} {F : V -> V},
  lamV A F <> pt -> lamV A F = graph F A.
Proof.
  intros A F Hne.
  destruct (classic_em (isPtBody A F)) as [Hpt | Hnpt].
  - exfalso. apply Hne. apply lamV_true. exact Hpt.
  - apply lamV_false. exact Hnpt.
Qed.

Theorem lamV_ne_pt_of : forall {A : V} {F : V -> V} {x : V},
  x ∈ˢ A -> F x <> pt -> lamV A F <> pt.
Proof.
  intros A F x Hx Hne.
  assert (Hnpt : ~ isPtBody A F).
  { intro Hpt. apply Hne. exact (Hpt x Hx). }
  rewrite (lamV_false Hnpt). apply graph_ne_pt.
Qed.

Theorem exists_ne_pt_of_lamV : forall {A : V} {F : V -> V},
  lamV A F <> pt -> exists x, x ∈ˢ A /\ F x <> pt.
Proof.
  intros A F Hne.
  destruct (classic_em (exists x, x ∈ˢ A /\ F x <> pt)) as [Hex | Hnex]; [exact Hex |].
  exfalso. apply Hne. apply lamV_eq_pt. intros x Hx.
  destruct (classic_em (F x = pt)) as [Heq | Hneq]; [exact Heq |].
  exfalso. apply Hnex. exists x. split; [exact Hx | exact Hneq].
Qed.

Theorem IsTy_piV : forall (A : V) (B : V -> V), IsTy (piV A B).
Proof.
  intros A B.
  destruct (classic_em (isPropFibres A B)) as [Hp | Hnp].
  - rewrite (piV_true Hp). apply IsTy_piR.
  - rewrite (piV_false Hnp). apply IsTy_piR.
Qed.

Theorem mem_piSet_of_mem_piV : forall {A f : V} {B : V -> V},
  f ∈ˢ piV A B -> f <> pt -> f ∈ˢ piSet A B.
Proof.
  intros A f B Hf Hne.
  destruct (classic_em (isPropFibres A B)) as [Hp | Hnp].
  - rewrite (piV_true Hp) in Hf.
    exfalso. apply Hne. exact (eq_pt_of_mem_piR_true Hf).
  - rewrite (piV_false Hnp) in Hf. exact Hf.
Qed.

Theorem app_mem_piV : forall {A f a : V} {B : V -> V},
  f ∈ˢ piV A B -> a ∈ˢ A -> app f a ∈ˢ B a.
Proof.
  intros A f a B Hf Ha.
  destruct (classic_em (isPropFibres A B)) as [Hp | Hnp].
  - rewrite (piV_true Hp) in Hf.
    apply (app_mem_piR (p := true) Hf Ha). intros _. exact Hp.
  - rewrite (piV_false Hnp) in Hf.
    apply (app_mem_piR (p := false) Hf Ha). discriminate.
Qed.

Theorem lamV_mem : forall {A : V} {F B : V -> V},
  (forall x, x ∈ˢ A -> F x ∈ˢ B x) ->
  (forall x, x ∈ˢ A -> IsTy (B x)) ->
  lamV A F ∈ˢ piV A B.
Proof.
  intros A F B HF HB.
  destruct (classic_em (isPropFibres A B)) as [Hp | Hnp].
  - rewrite (piV_true Hp).
    assert (Hpt : isPtBody A F).
    { intros x Hx. exact (eq_pt_of_mem_univ_zero (Hp x Hx) (HF x Hx)). }
    rewrite (lamV_true Hpt).
    exact (lamR_mem true HF).
  - rewrite (piV_false Hnp).
    assert (Hex : exists x0, x0 ∈ˢ A /\ ~ (B x0 ∈ˢ univ 0)).
    { destruct (classic_em (exists x0, x0 ∈ˢ A /\ ~ (B x0 ∈ˢ univ 0))) as [H1 | H1]; [exact H1 |].
      exfalso. apply Hnp. intros x Hx.
      destruct (classic_em (B x ∈ˢ univ 0)) as [H2 | H2]; [exact H2 |].
      exfalso. apply H1. exists x. split; [exact Hx | exact H2]. }
    destruct Hex as [x0 [Hx0 HB0]].
    destruct (HB x0 Hx0) as [Hu0 | Hstrict]; [contradiction |].
    pose proof (ne_pt_of_mem_strict Hstrict (HF x0 Hx0)) as Hne.
    pose proof (lamV_ne_pt_of Hx0 Hne) as Hlamne.
    rewrite (lamV_eq_graph Hlamne).
    simpl. apply graph_mem_piSet. exact HF.
Qed.

Theorem lamV_eta : forall {A f : V} {B : V -> V},
  f ∈ˢ piV A B ->
  (forall x, x ∈ˢ A -> IsTy (B x)) ->
  lamV A (fun x => app f x) = f.
Proof.
  intros A f B Hf HB.
  destruct (classic_em (f = pt)) as [-> | Hne].
  - apply lamV_eq_pt. intros x _. apply app_pt.
  - pose proof (mem_piSet_of_mem_piV Hf Hne) as Hpi.
    assert (Hnp : ~ isPropFibres A B).
    { intro Hp. rewrite (piV_true Hp) in Hf.
      apply Hne. exact (eq_pt_of_mem_piR_true Hf). }
    assert (Hex : exists x0, x0 ∈ˢ A /\ ~ (B x0 ∈ˢ univ 0)).
    { destruct (classic_em (exists x0, x0 ∈ˢ A /\ ~ (B x0 ∈ˢ univ 0))) as [H1 | H1]; [exact H1 |].
      exfalso. apply Hnp. intros x Hx.
      destruct (classic_em (B x ∈ˢ univ 0)) as [H2 | H2]; [exact H2 |].
      exfalso. apply H1. exists x. split; [exact Hx | exact H2]. }
    destruct Hex as [x0 [Hx0 HB0]].
    destruct (HB x0 Hx0) as [Hu0 | Hstrict]; [contradiction |].
    pose proof (app_mem_piSet Hpi Hx0) as Happx0.
    pose proof (ne_pt_of_mem_strict Hstrict Happx0) as Hne_app.
    pose proof (lamV_ne_pt_of (F := fun x => app f x) Hx0 Hne_app) as Hlamne.
    rewrite (lamV_eq_graph Hlamne).
    exact (graph_app_eq Hpi).
Qed.

Definition imaxNat (u v : nat) : nat :=
  match v with
  | 0 => 0
  | S _ => Nat.max u v
  end.

Theorem piV_mem_typeU : forall {u v : nat} {A : V} {B : V -> V},
  A ∈ˢ typeU u ->
  (forall x, x ∈ˢ A -> B x ∈ˢ typeU v) ->
  piV A B ∈ˢ typeU (imaxNat u v).
Proof.
  intros u [| v] A B HA HB.
  - simpl. apply mem_typeU_zero.
    assert (Hp : isPropFibres A B).
    { intros x Hx. apply mem_typeU_zero. exact (HB x Hx). }
    rewrite (piV_true Hp). simpl. apply truthVal_mem_univ_zero.
  - simpl imaxNat.
    assert (Hmax_pos : Nat.max u (S v) <> 0) by lia.
    apply mem_typeU_pos; [exact Hmax_pos |].
    split; [| apply IsTy_piV ].
    destruct (classic_em (isPropFibres A B)) as [Hp | Hnp].
    + rewrite (piV_true Hp). simpl.
      apply (univ_mono (Nat.le_0_l _)).
      apply truthVal_mem_univ_zero.
    + rewrite (piV_false Hnp). simpl.
      apply piSet_mem_univ; [exact Hmax_pos | |].
      * apply (univ_mono (Nat.le_max_l u (S v))).
        exact (mem_univ_of_mem_typeU HA).
      * intros x Hx.
        apply (univ_mono (Nat.le_max_r u (S v))).
        exact (mem_univ_of_mem_typeU (HB x Hx)).
Qed.

Theorem empty_mem_typeU : forall n : nat, empty ∈ˢ typeU n.
Proof.
  intros [| n].
  - simpl. apply empty_mem_univ.
  - apply mem_typeU_pos; [lia |].
    split; [apply empty_mem_univ | right; exact strict_empty].
Qed.

(** ** 5. Least Fixed Points Inside the Set Theory (`LfpSet`)
    Ported from:
    - whitepaper/Fragment/LfpSet.lean
    - ConLeche/SetTheory/Derive/LfpFam.lean
    - ConLeche/SetTheory/Derive/LfpTuple.lean
*)

Section LfpFam.

Variable (Idx : Type).

(** A family of members of `univ n` (`InUniv`, `LfpSet.lean:51`) *)
Definition InUniv (n : nat) (W : Idx -> V) : Prop :=
  forall i : Idx, W i ∈ˢ univ n.

(** Fibrewise inclusion of families (`FamLe`, `LfpSet.lean:54`) *)
Definition FamLe (W W' : Idx -> V) : Prop :=
  forall i : Idx, W i ⊆ˢ W' i.

Theorem FamLe_refl : forall W : Idx -> V, FamLe W W.
Proof.
  intros W i. apply Subset_refl.
Qed.

Theorem FamLe_trans : forall {W W' W'' : Idx -> V},
  FamLe W W' -> FamLe W' W'' -> FamLe W W''.
Proof.
  intros W W' W'' H1 H2 i. exact (Subset_trans (H1 i) (H2 i)).
Qed.

(** A closed family of `Phi`: in `univ n` and a pre-fixed point (`IsClosedFam`, `LfpSet.lean:62`) *)
Definition IsClosedFam (n : nat) (Phi : (Idx -> V) -> Idx -> V) (W : Idx -> V) : Prop :=
  InUniv n W /\ FamLe (Phi W) W.

(** Monotonicity of an operator on families in `univ n` (`MonoFam`, `LfpSet.lean:67`) *)
Definition MonoFam (n : nat) (Phi : (Idx -> V) -> Idx -> V) : Prop :=
  forall W W' : Idx -> V,
    InUniv n W -> InUniv n W' -> FamLe W W' -> FamLe (Phi W) (Phi W').

(** Operator maps families in `univ n` to families in `univ n` (`MapsFam`, `LfpSet.lean:73`) *)
Definition MapsFam (n : nat) (Phi : (Idx -> V) -> Idx -> V) : Prop :=
  forall W : Idx -> V, InUniv n W -> InUniv n (Phi W).

(** The least fixed point of `Phi` inside the set theory, separated from a bounding
    closed family `L0` (`lfpFamSet`, `LfpSet.lean:83`) *)
Definition lfpFamSet (n : nat) (Phi : (Idx -> V) -> Idx -> V) (L0 : Idx -> V) (i : Idx) : V :=
  sep (L0 i) (fun x => forall X : Idx -> V, IsClosedFam n Phi X -> x ∈ˢ X i).

Theorem mem_lfpFamSet : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V},
  IsClosedFam n Phi L0 ->
  forall (i : Idx) (x : V),
    x ∈ˢ lfpFamSet n Phi L0 i <->
    (forall X : Idx -> V, IsClosedFam n Phi X -> x ∈ˢ X i).
Proof.
  intros n Phi L0 HL0 i x.
  unfold lfpFamSet. rewrite mem_sep. split.
  - intros [_ H]. exact H.
  - intro H. split; [exact (H L0 HL0) | exact H].
Qed.

(** Leastness: `lfpFamSet` lies below every closed family (`lfpFamSet_least`, `LfpSet.lean:105`) *)
Theorem lfpFamSet_least : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 X : Idx -> V},
  IsClosedFam n Phi L0 ->
  IsClosedFam n Phi X ->
  FamLe (lfpFamSet n Phi L0) X.
Proof.
  intros n Phi L0 X HL0 HX i x Hx.
  apply (proj1 (mem_lfpFamSet HL0 i x) Hx X HX).
Qed.

(** Formation: fibres of `lfpFamSet` are in `univ n` (`lfpFamSet_mem`, `LfpSet.lean:111`) *)
Theorem lfpFamSet_mem : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V},
  IsClosedFam n Phi L0 ->
  InUniv n (lfpFamSet n Phi L0).
Proof.
  intros n Phi L0 [HL0 _] i.
  unfold lfpFamSet. apply sep_mem_univ. exact (HL0 i).
Qed.

(** Closure: `lfpFamSet` is a pre-fixed point (`lfpFamSet_closed`, `LfpSet.lean:121`) *)
Theorem lfpFamSet_closed : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V},
  IsClosedFam n Phi L0 ->
  MonoFam n Phi ->
  FamLe (Phi (lfpFamSet n Phi L0)) (lfpFamSet n Phi L0).
Proof.
  intros n Phi L0 HL0 Hmono i x Hx.
  apply (mem_lfpFamSet HL0 i x).
  intros X HX.
  apply (proj2 HX i x).
  apply (Hmono (lfpFamSet n Phi L0) X (lfpFamSet_mem HL0) (proj1 HX)
               (lfpFamSet_least HL0 HX) i x Hx).
Qed.

(** Post-fixed point (`lfpFamSet_fixed`, `LfpSet.lean:130`) *)
Theorem lfpFamSet_fixed : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V},
  IsClosedFam n Phi L0 ->
  MonoFam n Phi ->
  MapsFam n Phi ->
  FamLe (lfpFamSet n Phi L0) (Phi (lfpFamSet n Phi L0)).
Proof.
  intros n Phi L0 HL0 Hmono Hmaps.
  apply (lfpFamSet_least HL0).
  split.
  - apply Hmaps. exact (lfpFamSet_mem HL0).
  - apply Hmono.
    + apply Hmaps. exact (lfpFamSet_mem HL0).
    + exact (lfpFamSet_mem HL0).
    + exact (lfpFamSet_closed HL0 Hmono).
Qed.

(** Fixed-point equation (`lfpFamSet_eq`, `LfpSet.lean:137`) *)
Theorem lfpFamSet_eq : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V},
  IsClosedFam n Phi L0 ->
  MonoFam n Phi ->
  MapsFam n Phi ->
  forall i : Idx, Phi (lfpFamSet n Phi L0) i = lfpFamSet n Phi L0 i.
Proof.
  intros n Phi L0 HL0 Hmono Hmaps i.
  apply Subset_antisymm.
  - exact (lfpFamSet_closed HL0 Hmono i).
  - exact (lfpFamSet_fixed HL0 Hmono Hmaps i).
Qed.

(** Fibrewise separation of `lfpFamSet` (`sepFam`, `LfpSet.lean:143`) *)
Definition sepFam (n : nat) (Phi : (Idx -> V) -> Idx -> V) (L0 : Idx -> V)
    (P : Idx -> V -> Prop) (i : Idx) : V :=
  sep (lfpFamSet n Phi L0 i) (P i).

Theorem sepFam_mem : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V}
    (P : Idx -> V -> Prop),
  IsClosedFam n Phi L0 ->
  InUniv n (sepFam n Phi L0 P).
Proof.
  intros n Phi L0 P HL0 i.
  unfold sepFam. apply sep_mem_univ. exact (lfpFamSet_mem HL0 i).
Qed.

Theorem sepFam_le : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V}
    (P : Idx -> V -> Prop),
  FamLe (sepFam n Phi L0 P) (lfpFamSet n Phi L0).
Proof.
  intros n Phi L0 P i x Hx.
  unfold sepFam in Hx. apply mem_sep in Hx. exact (proj1 Hx).
Qed.

(** Structural induction principle on `lfpFamSet` (`lfpFamSet_induction`, `LfpSet.lean:155`) *)
Theorem lfpFamSet_induction : forall {n : nat} {Phi : (Idx -> V) -> Idx -> V} {L0 : Idx -> V}
    (P : Idx -> V -> Prop),
  IsClosedFam n Phi L0 ->
  MonoFam n Phi ->
  (forall (i : Idx) (x : V), x ∈ˢ Phi (sepFam n Phi L0 P) i -> P i x) ->
  forall (i : Idx) (x : V), x ∈ˢ lfpFamSet n Phi L0 i -> P i x.
Proof.
  intros n Phi L0 P HL0 Hmono HP i x Hx.
  assert (Hclosed : IsClosedFam n Phi (sepFam n Phi L0 P)).
  { split; [exact (sepFam_mem P HL0) |].
    intros j y Hy. unfold sepFam. apply mem_sep. split.
    - apply (lfpFamSet_closed HL0 Hmono j y).
      apply (Hmono (sepFam n Phi L0 P) (lfpFamSet n Phi L0)
                   (sepFam_mem P HL0) (lfpFamSet_mem HL0) (sepFam_le P) j y Hy).
    - exact (HP j y Hy). }
  pose proof (lfpFamSet_least HL0 Hclosed i x Hx) as Hsep.
  unfold sepFam in Hsep. apply mem_sep in Hsep. exact (proj2 Hsep).
Qed.

(** At a proposition (`univ 0`), the constant `{pt}` family is always closed (`closedFam_zero`, `LfpSet.lean:169`) *)
Theorem closedFam_zero : forall {Phi : (Idx -> V) -> Idx -> V},
  MapsFam 0 Phi ->
  IsClosedFam 0 Phi (fun _ : Idx => unitSet).
Proof.
  intros Phi Hmaps.
  assert (Htop : InUniv 0 (fun _ : Idx => unitSet)).
  { intro i. exact unitSet_mem_univ_zero. }
  split; [exact Htop |].
  intros i x Hx. apply mem_unitSet_iff.
  exact (eq_pt_of_mem_univ_zero (Hmaps _ Htop i) Hx).
Qed.

End LfpFam.

End SetTheoryDerived.
