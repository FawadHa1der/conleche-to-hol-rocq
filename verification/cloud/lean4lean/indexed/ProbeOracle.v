(** At one addition the observation problem can depend on a name
    outside any prescribed finite set. At zero or two, it cannot. *)
From Stdlib Require Import List Arith Lia NArith Bool.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import StratClosed Spectrum Escape LimitDecl MultiDecl FlexDecl
  SharedDecl SharedSearch SharedSpectrum SharedContext SharedCompare
  CutViewContext CutViewSharp ProbeOne ProbeUnary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma row_valid K k : valid input K (row k).
Proof.
  split;[exact (proj1 (CutViewSharp.row_ok k))|].
  intros n v [e|[]]. injection e as <- <-. split;
  apply (vlevel_wf_mono _ (Nat.le_0_l _)),strat_numeral_wf.
Qed.

Lemma split_profile : ~ profile input (row 1) (row 2).
Proof.
  intro p. exact (proj2 (proj2 (proj2 sharp)) (@stable_all _ _ _ _ 2 p)).
Qed.

Theorem sensitive K :
  stable input K (row 1) (row 2) 1 <-> ~ spare K (row 1) (row 2).
Proof.
  rewrite (characterization (row_valid K 1) (row_valid K 2)).
  split.
  - intros [_ [_ f]] h. exact (split_profile (f (or_introl h))).
  - intro h. pose proof (@row_no_escape 1) as l. pose proof (@row_no_escape 2) as r.
    split;[tauto|]. split;[|tauto].
    intro k. unfold initial. destruct k as [|k].
    + split;intros _ b bad;lia.
    + split;intros all;exfalso;[apply (@row_low 1)|apply (@row_low 2)];apply all;lia.
Qed.

Definition outside (names:list name) :=
  NameNum NameAnon (N.of_nat (S (list_max (map (fun n => match n with
  | NameNum _ i => N.to_nat i | _ => 0 end) names)))).

Lemma absent names : ~ In (outside names) names.
Proof.
  set (code := fun n => match n with NameNum _ i => N.to_nat i | _ => 0 end).
  intro m. pose proof (proj1 (list_max_le (map code names) _) (le_n _)) as bound.
  rewrite Forall_forall in bound. specialize (bound _ (in_map code _ _ m)).
  change (N.to_nat (N.of_nat (S (list_max (map code names)))) <= list_max (map code names)) in bound.
  rewrite Nat2N.id in bound. lia.
Qed.

(** This also rules out adaptive finite queries. At the all-unary
    oracle, collect the finite set visited on that one run. *)
Theorem no_finite_support names :
  exists K, (forall n, In n names -> K n = one n) /\
  (forall n, K n <= 1) /\
  stable input one (row 1) (row 2) 1 /\ ~ stable input K (row 1) (row 2) 1.
Proof.
  set (xs := [nameB;nameL;nameR;nameF] ++ names).
  set (c := outside xs). pose proof (@absent xs) as miss. fold c in miss.
  exists (fun n => if name_eqb n c then 1 else 0).
  split.
  - intros n m. destruct (name_eqb n c) eqn:e;[|reflexivity].
    apply name_eqb_eq in e. subst n. exfalso. apply miss,in_or_app. now right.
  - split;[intro n;destruct (name_eqb _ _);lia|].
    split;[exact (proj1 (proj2 (proj2 sharp)))|].
    rewrite sensitive. intro no. apply no. exists c.
    rewrite name_eqb_refl. unfold unused. cbn [row map fst]. unfold xs in miss.
    cbn [app In] in *. intuition lia.
Qed.

(** A uniform decision would decide whether every term in any
    given Boolean sequence is false (weak limited omniscience). *)
Definition encode (a:nat -> bool) : width :=
  fun n => match n with NameNum (NameNum NameAnon _) i =>
    if a (N.to_nat i) then 1 else 0 | _ => 0 end.

Theorem sequence a :
  stable input (encode a) (row 1) (row 2) 1 <-> forall i, a i = false.
Proof.
  rewrite sensitive. split.
  - intros no i. destruct (a i) eqn:y;[|reflexivity].
    exfalso. apply no. exists (NameNum (NameNum NameAnon 0%N) (N.of_nat i)).
    split;[unfold unused;cbn;intuition discriminate|]. split;[unfold unused;cbn;intuition discriminate|].
    unfold encode. rewrite Nat2N.id,y. lia.
  - intros all [n [_ [_ pos]]]. unfold encode in pos.
    destruct n as [| |[| |[| |] i] j];try discriminate;try lia.
    rewrite all in pos. lia.
Qed.

Print Assumptions row_valid.
Print Assumptions split_profile.
Print Assumptions sensitive.
Print Assumptions absent.
Print Assumptions no_finite_support.
Print Assumptions sequence.
