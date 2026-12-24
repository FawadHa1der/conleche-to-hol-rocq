(** On this entire family, both public inference and public checking
    have a depth threshold independent of the two lengths. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Arrows BottomWorld PrefixMatchAlias BottomView BottomSelf
  PrefixMatchBridge MotiveDeclHistory SpineInfer PolicyLink SeedGraph SeedCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SeedTower SeedInstall.
From Joint Require AtomCost BottomCost BottomCompare BottomCheck SpineType CallReader.

Definition edges b m n := repeat (edge_at b m) n.
Definition source_fuel b := S (Nat.max 1 (BottomCompare.bill (D b) (D b))).

Lemma same_raw b m n : raw_term (example b m n)=term (edges b m n) (ident b).
Proof.
  induction n as [|n ih];[reflexivity|]. unfold example,edges in *.
  cbn [chain repeat raw_term term]. now rewrite head_label,ih.
Qed.

Lemma same_view b m n : view (example b m n)=readback (edges b m n) (ident b).
Proof.
  induction n as [|n ih];[reflexivity|]. unfold example,edges in *.
  cbn [chain repeat SeedGraph.view readback]. now rewrite head_label,ih.
Qed.

Lemma found_all b m n : Forall (found (table b m)) (edges b m n).
Proof.
  induction n as [|n ih];constructor;[|exact ih].
  exists exposed,(value b m). exact (hit b (Nat.le_refl m)).
Qed.

Lemma bill b m n :
  SpineInfer.cost (edges b m (S n)) [] (ident b)=
    (Nat.max 1 (BottomCompare.bill (D b) (D b)), AtomCost.returns (D b)).
Proof.
  set (d:=BottomCompare.bill (D b) (D b)).
  assert (ok:BottomCompare.same (D b) (D b)=true) by (apply BottomCompare.agrees;reflexivity).
  induction n as [|n ih].
  - change (BottomCost.supplied (D b) (D b) (1,AtomCost.returns (D b))=
      (Nat.max 1 d, AtomCost.returns (D b))).
    unfold BottomCost.supplied. cbn [fst snd]. rewrite ok. unfold d. f_equal. lia.
  - change (BottomCost.supplied (D b) (D b) (SpineInfer.cost (edges b m (S n)) [] (ident b))=
      (Nat.max 1 d, AtomCost.returns (D b))).
    rewrite ih. unfold BottomCost.supplied. cbn [fst snd]. rewrite ok. unfold d. f_equal. lia.
Qed.

Theorem inference b m n f :
  infer f (table b m) [] empty_context (raw_term (example b m (S n)))=
   if source_fuel b<=?f then Accept (paint (D b)) else Decline OutOfFuel.
Proof.
  rewrite same_raw,(@SpineInfer.inference _ _ [] _ _ (found_all b m (S n))),bill.
  reflexivity.
Qed.

Theorem checking b m n f :
  check f (table b m) [] empty_context (raw_term (example b m (S n))) (paint (D b))=
   if source_fuel b<=?f then Accept tt else Decline OutOfFuel.
Proof.
  rewrite same_raw,(@SpineInfer.checking _ _ [] _ _ _ (found_all b m (S n))),bill.
  unfold BottomCheck.decision,BottomCheck.price. cbn [snd fst].
  rewrite (proj2 (BottomCompare.agrees _ _) eq_refl),Nat.max_l by lia. reflexivity.
Qed.

Theorem semantic b m n tr E :
  certified (table b m) tr E ->
  VHasType E 0 [] (view (example b m (S n))) (A (D b)).
Proof.
  intro state. rewrite same_view.
  apply (@SpineType.accepted _ (VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state))
    (PrefixMatchBridge.safe state) 0 []
    _ _ _ (@SpineType.lookup _ _ _ [] _ state (found_all b m (S n)))).
  rewrite bill. unfold BottomCheck.decision. cbn [snd].
  now rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
Qed.

Lemma small_budget : alias_fuel (leaf 0)=2 /\ source_fuel (leaf 0)=2.
Proof. split;reflexivity. Qed.

(** Two units of fuel suffice to check the declarations and type the call.
    The last two clauses state the result at the level of the cost model. *)
Theorem witness :
  let b:=leaf 0 in
  let e:=table b 315 in
  let z:=example b 315 317 in
  check_declarations 2 [] (inputs b 315)=Accept e /\
  certifiable e /\ linked e 0 z /\
  CallReader.read [] 0 (raw_term z)=Some (view z) /\
  check 2 e [] empty_context (raw_term z) (paint (D b))=Accept tt /\
  (forall tr E,certified e tr E -> VHasType E 0 [] (view z) (A (D b))) /\
  (forall f,result_at e [] empty_context normal_whnf_rounds f (cost false z)=Decline OutOfFuel) /\
  (forall f,result_at e [] empty_context eager_whnf_rounds f (cost false z)=
     if 2<=?f then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  intros b e z. split;[exact (@SeedInstall.public b 315 2 (Nat.le_refl 2))|].
  split;[exact (certified_table b 315)|].
  split;[exact (SeedInstall.closed b 315 317)|].
  split;[exact (SeedGraph.reader (SeedInstall.closed b 315 317))|].
  split;[exact (checking b 315 316 2)|].
  split;[exact (@semantic b 315 316)|exact (SeedTower.gap b e [] empty_context)].
Qed.

Print Assumptions same_raw.
Print Assumptions same_view.
Print Assumptions found_all.
Print Assumptions bill.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions semantic.
Print Assumptions small_budget.
Print Assumptions witness.
