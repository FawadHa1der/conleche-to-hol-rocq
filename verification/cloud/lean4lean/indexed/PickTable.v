(** The list of actual LeanPort names is oldest first. Graphs and
    environments are newest first. Positions outside the list are
    never used by the visibility and execution theorems. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SpineInfer.

Definition separate (ns:list name) := NoDup ns.
Definition at_name (ns:list name) i := nth i ns NameAnon.
Lemma distinct ns i j : separate ns -> i<length ns -> j<length ns -> i<>j ->
  name_eqb (at_name ns i) (at_name ns j)=false.
Proof.
  intros apart li lj ne. destruct (name_eqb _ _) eqn:e;[|reflexivity].
  apply name_eqb_eq in e. exfalso. exact (ne (proj1 (NoDup_nth ns NameAnon) apart i j li lj e)).
Qed.

Section Names.
Variable ns:list name.
Definition call i x := EApp (EConst (at_name ns i) []) x.
Fixpoint calls (w:word) x :=
  match w with []=>x | i::u=>call i (calls u x) end.
Definition value a w := ELam NameAnon BDefault (paint a) (calls w (EBVar 0)).
Definition node a j w := entry exposed (at_name ns j) [] (paint (D a)) (value a w).
Definition request a j w := submit exposed (at_name ns j) [] (paint (D a)) (value a w).
Fixpoint table a (gs:graph) :=
  match gs with []=>[] | w::xs=>node a (length xs) w::table a xs end.
Fixpoint inputs a (gs:graph) :=
  match gs with []=>[] | w::xs=>inputs a xs++[request a (length xs) w] end.
Definition edge a j := SpineInfer.link (at_name ns j) a a.
Definition edges a w := map (edge a) w.

Lemma length_table a gs : length (table a gs)=length gs.
Proof. induction gs;[reflexivity|now cbn;rewrite IHgs]. Qed.
Lemma prior a gs w j : separate ns -> S (length gs)<=length ns -> j<length gs ->
  find_decl (at_name ns j) (table a (w::gs))=find_decl (at_name ns j) (table a gs).
Proof.
  intros apart len lt. cbn [table find_decl node entry exposed decl_name].
  rewrite distinct by (try assumption;lia). reflexivity.
Qed.
Lemma fresh a gs j : separate ns -> length gs<=length ns -> j<length ns ->
  length gs<=j -> find_decl (at_name ns j) (table a gs)=None.
Proof.
  induction gs as [|w gs ih];[reflexivity|]. cbn [length table find_decl node entry exposed decl_name].
  intros apart len lt le. rewrite distinct by (try assumption;lia). apply ih;auto;lia.
Qed.
Lemma lookup a gs j : separate ns -> length gs<=length ns -> j<length gs ->
  exists w, find_decl (at_name ns j) (table a gs)=Some (node a j w).
Proof.
  induction gs as [|w gs ih];cbn [length];intros apart len lt;[lia|].
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - exists w. cbn [table find_decl node entry exposed decl_name]. now rewrite name_eqb_refl.
  - rewrite prior by (try assumption;lia). apply ih;auto;lia.
Qed.
Lemma found a gs w : separate ns -> length gs<=length ns ->
  below (length gs) w -> Forall (SpineInfer.found (table a gs)) (edges a w).
Proof.
  intros apart len. unfold edges. induction 1 as [|j u lt _ ih];constructor;[|exact ih].
  destruct (@lookup a gs j apart len lt) as [v get]. exists exposed,(value a v). exact get.
Qed.
Lemma spine a w t : calls w (body t)=SpineInfer.term (edges a w) t.
Proof. induction w as [|j w ih];[reflexivity|]. cbn [calls]. rewrite ih. reflexivity. Qed.
End Names.

Print Assumptions distinct.
Print Assumptions length_table.
Print Assumptions prior.
Print Assumptions fresh.
Print Assumptions lookup.
Print Assumptions found.
Print Assumptions spine.
