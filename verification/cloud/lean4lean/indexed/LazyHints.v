(** An unbounded gap between two admitted alias chains. All types
    and values match. Only reducibility hints differ. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations.
From Joint Require Import PrefixMatchAlias LazyCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition key i := NameNum NameAnon (N.of_nat i).
Definition value i := match i with
  | 0 => ESort LZero
  | S j => EConst (key j) []
  end.
Definition target := ESort (LSucc LZero).
Definition hint (graded:bool) i :=
  if graded then HintRegular (N.of_nat i) else HintAbbrev.
Definition piece graded i :=
  entry (definition (hint graded i)) (key i) [] target (value i).
Fixpoint ladder graded n :=
  match n with
  | 0 => []
  | S i => piece graded i :: ladder graded i
  end.

Lemma distinct i j : i <> j -> name_eqb (key i) (key j) = false.
Proof.
  intro h. change ((N.of_nat i =? N.of_nat j)%N = false).
  apply N.eqb_neq. lia.
Qed.

Lemma lookup graded n i : i < n ->
  find_decl (key i) (ladder graded n) = Some (piece graded i).
Proof.
  induction n;intro lt;[lia|].
  change ((if name_eqb (key i) (key n) then Some (piece graded n)
           else find_decl (key i) (ladder graded n)) = Some (piece graded i)).
  destruct (Nat.eq_dec i n) as [->|neq].
  - now rewrite name_eqb_refl.
  - rewrite distinct by exact neq. apply IHn. lia.
Qed.

Lemma free graded n : find_decl (key n) (ladder graded n) = None.
Proof.
  assert (forall i, n <= i -> find_decl (key i) (ladder graded n) = None).
  { induction n;intros i le;[reflexivity|].
    change ((if name_eqb (key i) (key n) then Some (piece graded n)
             else find_decl (key i) (ladder graded n)) = None).
    rewrite distinct by lia. apply IHn. lia. }
  auto.
Qed.

Lemma stale i : core_alpha_eq (value (S i)) (value i) = false.
Proof.
  destruct i;[reflexivity|].
  change (name_eqb (key (S i)) (key i) && true = false).
  now rewrite distinct by lia.
Qed.

Lemma reflexive i : core_alpha_eq (value i) (value i) = true.
Proof.
  destruct i;[reflexivity|].
  change (name_eqb (key i) (key i) && true = true).
  now rewrite name_eqb_refl.
Qed.

Section Execution.
Variables (graded:bool) (n k:nat) (g:context).
Let ds := ladder graded n.
Let rec := inference_only (checker (S k) ds []).

Lemma get i : i < n -> get_constant ds [] (key i) [] = Accept (piece graded i).
Proof.
  intro lt. unfold ds,get_constant. now rewrite lookup by exact lt.
Qed.

Lemma cheap i : i <= n -> whnf_core_method rec true g (value i) = Accept (value i).
Proof.
  destruct i;intro le;[reflexivity|].
  change (whnf_core_step (checker k ds []) k ds [] true g (value (S i)) = Accept (value (S i))).
  cbn [value whnf_core_step]. now rewrite get by lia.
Qed.

Lemma exposes i : i < n -> core_unfold ds [] (value (S i)) = Accept (Some (value i)).
Proof.
  intro lt. cbn [value core_unfold core_spine]. rewrite get by exact lt.
  destruct i;reflexivity.
Qed.

Lemma info i : i < n -> core_delta_info ds (value (S i)) = Some (piece graded i).
Proof.
  intro lt. unfold core_delta_info,ds. cbn [value core_spine fst].
  now rewrite lookup by exact lt.
Qed.

Lemma side_choice i : i < n ->
  core_delta_sides ds (value (S i)) (value i) =
  (true,match i with 0 => true | S _ => negb graded end).
Proof.
  intro lt. unfold core_delta_sides. rewrite info by exact lt.
  destruct i;[reflexivity|]. rewrite info by lia.
  destruct graded;[|reflexivity].
  change ((if (N.of_nat (S i) <? N.of_nat i)%N then (false,true)
    else if (N.of_nat i <? N.of_nat (S i))%N then (true,false) else (true,true))
    = (true,false)).
  destruct (N.ltb_spec (N.of_nat (S i)) (N.of_nat i)),
    (N.ltb_spec (N.of_nat i) (N.of_nat (S i)));try lia;reflexivity.
Qed.

Lemma safe i : i < n -> other rec (S k) ds g (value (S i)) (value i) = true.
Proof.
  intro lt. unfold other,core_offset,core_delta_congruent,core_opposite_projection.
  assert (no_nat : core_nat_ready ds = false).
  { clear lt. unfold ds,core_nat_ready. generalize n. induction n0 as [|j ih];[reflexivity|]. exact ih. }
  rewrite no_nat,info by exact lt.
  destruct i;[reflexivity|]. rewrite info by lia.
  destruct graded;[|reflexivity].
  assert (neq : (N.of_nat (S i) =? N.of_nat i)%N = false) by (apply N.eqb_neq;lia).
  cbn [probes effective_hints decl_kind_of decl_hints entry piece hint].
  now rewrite neq.
Qed.

Lemma step i : i < n -> advance rec ds [] g (value (S i)) (value i) =
  Some (value i,value (if graded then i else Nat.pred i)).
Proof.
  intro lt. unfold advance. rewrite side_choice by exact lt. unfold side.
  rewrite exposes by exact lt. destruct i.
  - destruct graded;reflexivity.
  - rewrite exposes by lia. destruct (negb graded) eqn:b;cbn [resume];
      rewrite !cheap by lia;destruct graded;try discriminate;reflexivity.
Qed.
End Execution.

Print Assumptions distinct.
Print Assumptions lookup.
Print Assumptions free.
Print Assumptions stale.
Print Assumptions reflexive.
Print Assumptions get.
Print Assumptions cheap.
Print Assumptions exposes.
Print Assumptions info.
Print Assumptions side_choice.
Print Assumptions safe.
Print Assumptions step.
