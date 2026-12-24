(** A sharper hierarchy of observations. A sort can reach ANY
    product iff it is equal to a fixed product at its canonical
    type iff selector equality holds two levels up. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed StrengthClosed ErasedRank GenericRank
  Spectrum SortPath Marked MarkedEval MarkedSound ConstantGraph Eventual Unbounded
  CollapseExact MultiDecl MultiMark MultiSort FlexDecl SharedDecl SharedLevel
  SharedSearch SharedSpectrum CutView CutViewSort.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition twice v := VLSucc (VLSucc v).
Definition cheap E v :=
  collapsed E \/ exists n, at_number E n /\ shallow n v.

Lemma cheap_exact E W v : VEnvWF E -> vlevel_wf W v ->
  (cheap E v <-> equal_selectors E W (twice v)).
Proof.
  intros wf w. unfold twice. rewrite (@selector_spectrum E W (VLSucc (VLSucc v)) wf w).
  pose proof (ceiling_spec v) as h. cbn [ceiling]. destruct (ceiling v) as [k|].
  - cbn [option_map]. split.
    + intros [all|[n [s q]]].
      * exists (VSort VLZero). apply (proj2 (all 0 [] _ _ _ I)).
        cbn [Legal length projection]. pose proof (strat_numeral_wf (S (S k))).
        repeat split;try assumption;try lia; apply strat_numeral_wf.
      * specialize (q []). rewrite h in q. exact (downward wf q s).
    + intro a. right. exists (S (S k)). split;[exact a|intro ls;now rewrite h].
  - split;[|now left]. intros [a|[n [s q]]];[exact a|].
    destruct (h n) as [ls l]. specialize (q ls). lia.
Qed.

Definition twin u := VForallE (VSort u) (VSort u).

Lemma to_twin E W G u : VEnvWF E -> VCtxWF E W G -> vlevel_wf W u ->
  cheap E u -> VIsDefEq E W G (VSort u) (twin u) (VSort (VLSucc u)).
Proof.
  intros wf g w h. apply (cheap_exact wf w) in h.
  apply (projections_untyped_iff wf (v:=twice u) w) in h.
  apply (proj2 (erased_rank_iff wf (v:=twice u) w)) in h.
  apply h; [exact g|exact (VHasType_sort E W G (VLSucc u) w)|exact (VHasType_sort E W G u w)|].
  eapply VDF_defeqDF; [|exact (VHasType_forallE (VHasType_sort E W G u w)
    (VHasType_sort E W _ u w))].
  refine (@VDF_sortDF E W G (VLIMax (VLSucc u) (VLSucc u)) (VLSucc u) (conj w w) w _).
  intro ls. cbn [vlevel_eval vlevel_imax_nat]. lia.
Qed.

Lemma product_low A B n m i j : eqv (M n m i j) (pi A B) -> S (S i) <= n.
Proof.
  intro h. pose proof (h atom) as a. pose proof (h (ty atom)) as b.
  cbn [M U pi] in a,b.
  destruct (Nat.lt_ge_cases i n) as [lo|hi].
  - assert (n <> S i) by (intro e; exact (proj1 a (or_introl e))). lia.
  - exact (False_rect _ (proj1 b (proj2 (mark_test n m i j) hi))).
Qed.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma product_bound W G u A B :
  cast_path E W G (VSort u) (VForallE A B) -> cheap E u.
Proof.
  intro path. destruct (cutoff_cases ok) as [[n [hit [no _]]]|[[all no]|c]].
  - right. exists n. split;[exact hit|]. intro ls.
    exact (product_low (path_value ok (marked_hierarchy n 0 ls [])
      (finite_ext n 0 ls []) (cutoff 0 ls [] no) path)).
  - right. pose proof (product_low (path_value ok (horizon_sem 0 [])
      (horizon_ext 0 []) (eventual 0 [] no) path)) as low.
    change (S (S (rank (classify u))) <= 2) in low.
    pose proof (ceiling_spec u) as h. rewrite ceiling_classify in h.
    destruct (classify u) as [i|i];[|cbn [rank] in low;lia].
    exists (S (S i)). split; [apply all|intro ls; now rewrite h].
  - now left.
Qed.

Context {W:nat} {G:list VExpr} (wg:VCtxWF E W G).

Theorem product_exact u : vlevel_wf W u ->
  ((exists A B, cast_path E W G (VSort u) (VForallE A B)) <->
   equal_selectors E W (twice u)).
Proof.
  intro w. rewrite <- (@cheap_exact E W u wf w). split.
  - intros [A [B h]]. exact (product_bound h).
  - intro h. exists (VSort u),(VSort u). exact (cast_edge (to_twin wf wg w h)).
Qed.

Theorem twin_exact u : vlevel_wf W u ->
  (VIsDefEq E W G (VSort u) (twin u) (VSort (VLSucc u)) <->
    equal_selectors E W (twice u)).
Proof.
  intro w. rewrite <- (@cheap_exact E W u wf w). split.
  - intro e. exact (product_bound (cast_edge e)).
  - apply (to_twin wf wg w).
Qed.

Theorem prop_exact u : vlevel_wf W u ->
  (VHasType E W G (VSort u) (VSort VLZero) <->
   equal_selectors E W (twice (VLSucc u))).
Proof.
  intro w. unfold E. rewrite (sort_types ok wg w (I : vlevel_wf W VLZero)),
    <- (@cheap_exact (world J K rs) W (VLSucc u) wf w).
  split.
  - intros [c|[n [s [e|[p _]]]]]; [now left|discriminate (e [])|].
    right. now exists n.
  - intros [c|[n [s p]]]; [now left|]. right. exists n. split;[exact s|].
    right. split; [exact p|]. intro ls. specialize (p ls). cbn [vlevel_eval] in *. lia.
Qed.

Theorem bottom_exact u : vlevel_wf W u ->
  (VHasType E W G (VSort u) strat_bottom <->
   equal_selectors E W (twice (VLSucc u))).
Proof.
  intro w. rewrite <- (@cheap_exact E W (VLSucc u) wf w). split.
  - intro h. exact (product_bound (sort_path wf wg h)).
  - intros [c|[n [s p]]].
    + apply (proj2 (c W G _ _ _ wg)). split;[exact w|]. split;[exact w|].
      cbn [strat_bottom Legal]. split; [exact I|lia].
    + assert (q : 3 <= n) by (specialize (p []); cbn in p;lia).
      exact (cast_apply (low_path wf s wg q (u:=VLSucc u) w p) (VHasType_sort E W G u w)).
Qed.
End Block.

Theorem heads_exact J K rs : valid J K rs ->
  (SortedHeadDisjoint (world J K rs) <-> ~ at_number (world J K rs) 2).
Proof.
  intro ok. pose proof (VEnvDeclsWF_to_VEnvWF (trace ok)) as wf.
  split.
  - intros dis hit.
    assert (tiny : cheap (world J K rs) VLZero).
    { right. exists 2. split; [assumption|intro ls;apply le_n]. }
    exact (dis 0 [] VLZero _ _ I (ex_intro _ _ (@to_twin _ 0 [] VLZero wf I I tiny))).
  - intros no W G u A B wg [v e].
    assert (p : cheap (world J K rs) u) by exact (product_bound ok (cast_edge e)).
    apply no. destruct p as [all|[n [s l]]].
    + apply (@cheap_exact _ 0 VLZero wf I). now left.
    + specialize (l []). exact (@downward _ n 2 wf ltac:(lia) s).
Qed.

Print Assumptions cheap_exact.
Print Assumptions to_twin.
Print Assumptions product_low.
Print Assumptions product_bound.
Print Assumptions product_exact.
Print Assumptions twin_exact.
Print Assumptions prop_exact.
Print Assumptions bottom_exact.
Print Assumptions heads_exact.
