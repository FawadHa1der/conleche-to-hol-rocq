(** Linear pieces of LeanPort levels on a fixed support.
    A nonzero charge encodes one plus a slope's additive offset.
    Only coordinates enabled by the support can carry a slope. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition face U s xs := forall i, i < U -> nth i s 0 = Nat.min 1 (nth i xs 0).

Lemma unit_face U s xs : face U s xs -> face U s s.
Proof.
  intros p i inside. specialize (p i inside). lia.
Qed.

Lemma positive U s xs i : face U s xs -> i < U -> 0 < nth i s 0 ->
  nth i s 0 = 1 /\ 0 < nth i xs 0.
Proof. intros p a b. specialize (p i a). lia. Qed.

Lemma minimum U s xs e : face U s xs -> vlevel_wf U e -> val s e <= val xs e.
Proof.
  intros p w. apply (@ZeroFace.mono _ _ _ _ w).
  intros i lt. specialize (p i lt). lia.
Qed.

Lemma branch U s xs e : face U s xs -> vlevel_wf U e ->
  (val s e = 0 <-> val xs e = 0).
Proof.
  intros p w. induction e as [|a ih|a ih b jh|a ih b jh|i];
    cbn [vlevel_wf vlevel_eval] in *;try lia.
  - specialize (ih (proj1 w)). specialize (jh (proj2 w)). lia.
  - specialize (jh (proj2 w)). unfold vlevel_imax_nat. destruct (val s b),(val xs b);lia.
  - specialize (p i w). lia.
Qed.

Fixpoint charge s i e :=
  match e with
  | VLZero => 0
  | VLParam j => if i =? j then 1 else 0
  | VLSucc a => match charge s i a with 0 => 0 | S n => S (S n) end
  | VLMax a b => Nat.max (charge s i a) (charge s i b)
  | VLIMax a b => if val s b =? 0 then 0 else Nat.max (charge s i a) (charge s i b)
  end.

Lemma lower U s xs i e :
  face U s xs -> vlevel_wf U e -> 0 < charge s i e ->
  nth i xs 0 + charge s i e <= S (val xs e).
Proof.
  intros p w. induction e as [|a ih|a ih b jh|a ih b jh|j];
    cbn [vlevel_wf vlevel_eval charge] in *;try lia.
  - specialize (ih w). destruct (charge s i a);lia.
  - specialize (ih (proj1 w)). specialize (jh (proj2 w)). lia.
  - pose proof (branch p (proj2 w)) as z.
    specialize (ih (proj1 w)). specialize (jh (proj2 w)).
    unfold vlevel_imax_nat. destruct (Nat.eqb_spec (val s b) 0),(val xs b);lia.
  - destruct (Nat.eqb_spec i j);[subst|];lia.
Qed.

Lemma ceiling_charge U s i e :
  face U s s -> i < U -> 0 < nth i s 0 -> vlevel_wf U e ->
  charge s i e <= val s e.
Proof.
  intros p lt hit w. destruct (Nat.eq_dec (charge s i e) 0);[lia|].
  pose proof (@lower U s s i e p w ltac:(lia)). lia.
Qed.

Definition source U s xs e :=
  exists i, i < U /\ 0 < nth i s 0 /\ 0 < charge s i e /\
            S (val xs e) <= nth i xs 0 + charge s i e.

Lemma join U s xs a b e :
  (val s a < val xs a -> source U s xs a) ->
  (val s b < val xs b -> source U s xs b) ->
  val s e = Nat.max (val s a) (val s b) ->
  val xs e = Nat.max (val xs a) (val xs b) ->
  (forall i, charge s i e = Nat.max (charge s i a) (charge s i b)) ->
  val s e < val xs e -> source U s xs e.
Proof.
  intros left right lo hi prices up. destruct (le_lt_dec (val xs a) (val xs b)).
  - destruct (right ltac:(lia)) as (i & inside & live & paid & win).
    exists i. rewrite prices. repeat split;lia.
  - destruct (left ltac:(lia)) as (i & inside & live & paid & win).
    exists i. rewrite prices. repeat split;lia.
Qed.

Theorem active U s xs e : face U s xs -> vlevel_wf U e ->
  val s e < val xs e -> source U s xs e.
Proof.
  intros p w. induction e as [|a ih|a ih b jh|a ih b jh|j];cbn [vlevel_wf] in w.
  - cbn. lia.
  - cbn [vlevel_eval]. intro lt.
    destruct (ih w ltac:(lia)) as (i & inside & live & paid & win).
    exists i. cbn [vlevel_eval charge]. destruct (charge s i a);repeat split;lia.
  - exact (join (e:=VLMax a b) (ih (proj1 w)) (jh (proj2 w)) eq_refl eq_refl
      (fun _ => eq_refl)).
  - pose proof (branch p (proj2 w)) as z.
    destruct (Nat.eq_dec (val s b) 0) as [off|on].
    + cbn [vlevel_eval]. rewrite off,(proj1 z off). cbn. lia.
    + apply (join (ih (proj1 w)) (jh (proj2 w))).
      * cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val s b);[lia|reflexivity].
      * cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val xs b);[lia|reflexivity].
      * intro i. cbn [charge]. now rewrite (proj2 (Nat.eqb_neq _ _) on).
  - cbn [vlevel_eval]. intro lt. specialize (p j w).
    exists j. cbn [charge vlevel_eval]. rewrite Nat.eqb_refl. repeat split;lia.
Qed.

Print Assumptions unit_face.
Print Assumptions positive.
Print Assumptions minimum.
Print Assumptions branch.
Print Assumptions lower.
Print Assumptions ceiling_charge.
Print Assumptions join.
Print Assumptions active.
Lemma depth_charge s i e : charge s i e <= S (depth e).
Proof.
  induction e as [|a ih|a ih b jh|a ih b jh|j];cbn [charge depth];try lia.
  - destruct (charge s i a);lia.
  - destruct (val s b =? 0);lia.
  - destruct (i =? j);lia.
Qed.

Print Assumptions depth_charge.
