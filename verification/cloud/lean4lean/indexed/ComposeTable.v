From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SeedInstall SpineInfer.

Definition call i x := EApp (EConst (index i) []) x.
Fixpoint calls (w:word) x :=
  match w with []=>x | i::u=>call i (calls u x) end.
Definition value a w := ELam NameAnon BDefault (paint a) (calls w (EBVar 0)).
Definition node a j w := entry exposed (index j) [] (paint (D a)) (value a w).
Definition request a j w := submit exposed (index j) [] (paint (D a)) (value a w).
Fixpoint table a (gs:graph) :=
  match gs with []=>[] | w::xs=>node a (length xs) w::table a xs end.
Fixpoint inputs a (gs:graph) :=
  match gs with []=>[] | w::xs=>inputs a xs++[request a (length xs) w] end.
Definition edge a j := SpineInfer.link (index j) a a.
Definition edges a w := map (edge a) w.
Lemma length_table a gs : length (table a gs)=length gs.
Proof. induction gs;[reflexivity|now cbn;rewrite IHgs]. Qed.
Lemma prior a gs w j : j<length gs ->
  find_decl (index j) (table a (w::gs))=find_decl (index j) (table a gs).
Proof.
  intro lt. change ((if name_eqb (index j) (index (length gs)) then Some (node a (length gs) w)
    else find_decl (index j) (table a gs))=find_decl (index j) (table a gs)).
  rewrite SeedInstall.distinct by lia. reflexivity.
Qed.
Lemma fresh a gs j : length gs<=j -> find_decl (index j) (table a gs)=None.
Proof.
  induction gs as [|w gs ih];[reflexivity|]. cbn [length]. intro le.
  change ((if name_eqb (index j) (index (length gs)) then Some (node a (length gs) w)
    else find_decl (index j) (table a gs))=None).
  rewrite SeedInstall.distinct by lia. apply ih;lia.
Qed.
Lemma lookup a gs j : j<length gs ->
  exists w, find_decl (index j) (table a gs)=Some (node a j w).
Proof.
  induction gs as [|w gs ih];cbn [length];intro lt;[lia|].
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - exists w. change ((if name_eqb (index (length gs)) (index (length gs)) then Some (node a (length gs) w)
      else find_decl (index (length gs)) (table a gs))=Some (node a (length gs) w)).
    now rewrite name_eqb_refl.
  - rewrite prior by lia. apply ih;lia.
Qed.
Lemma found a gs w : below (length gs) w -> Forall (SpineInfer.found (table a gs)) (edges a w).
Proof.
  unfold edges. induction 1 as [|j u lt _ ih];constructor;[|exact ih].
  destruct (@lookup a gs j lt) as [v get]. exists exposed,(value a v). exact get.
Qed.
Lemma spine a w t : calls w (body t)=SpineInfer.term (edges a w) t.
Proof. induction w as [|j w ih];[reflexivity|]. cbn [calls]. rewrite ih. reflexivity. Qed.

Print Assumptions length_table.
Print Assumptions prior.
Print Assumptions fresh.
Print Assumptions lookup.
Print Assumptions found.
Print Assumptions spine.
