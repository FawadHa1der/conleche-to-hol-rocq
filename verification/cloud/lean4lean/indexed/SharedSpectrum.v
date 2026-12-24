(** Exact classification for any finite valid block. Numerical
    reachability is coverage of cuts. Full collapse additionally
    requires a valuation outrunning the input by more than the
    syntactic successor depth of the motive. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition symbolic b x :=
  if x <=? b then strat_numeral (Nat.min x 1) else VLSucc a.

Lemma symbolic_wf b xs : Forall (vlevel_wf 1) (map (symbolic b) xs).
Proof.
  apply Forall_forall. intros u m. apply in_map_iff in m. destruct m as [x [<- _]].
  unfold symbolic. destruct (x <=? b); [|exact (le_n 1)].
  exact (vlevel_wf_mono _ (Nat.le_0_l 1) (strat_numeral_wf _)).
Qed.

Lemma symbolic_eval b xs v ls :
  vlevel_eval ls (vlevel_inst (map (symbolic b) xs) v) =
  vlevel_eval (map (pulse b (vlevel_eval ls a)) xs) v.
Proof.
  rewrite vlevel_inst_eval,map_map. f_equal. apply map_ext. intro x.
  unfold symbolic,pulse. destruct (x <=? b); [apply strat_numeral_eval|reflexivity].
Qed.

Lemma escape_instance u v xs : gap u v xs ->
  exists us i, Forall (vlevel_wf 1) us /\
    ceiling (vlevel_inst us u) = Some i /\ ceiling (vlevel_inst us v) = None.
Proof.
  intro h. set (b := vlevel_eval xs u). set (us := map (symbolic b) xs).
  assert (bound : forall ls, vlevel_eval ls (vlevel_inst us u) <= S (depth u)).
  { intro ls. unfold us. rewrite symbolic_eval.
    exact (proj1 (proj2 (pulsed b (vlevel_eval ls a) xs u)) (le_n b)). }
  destruct (fixed_below bound) as [i e]. exists us,i.
  split; [apply symbolic_wf|]. split; [exact e|]. apply ceiling_none.
  intro t. exists [t]. unfold us. rewrite symbolic_eval.
  exact (Nat.lt_le_incl _ _ (proj2 (proj2 (pulsed b t xs v)) h)).
Qed.

(** No test has to inspect cuts above the maximum output depth. *)
Definition reaches J K rs k :=
  forallb (crossb J K rs) (seq 0 (Nat.min k (S (limit rs)))).
Definition passes J K rs u :=
  match ceiling u with Some k => reaches J K rs k | None => totalb J K rs end.

Section Exact.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma concrete xs v :
  equal_selectors E 0 (vlevel_inst (map strat_numeral xs) v) <->
  at_number E (vlevel_eval xs v).
Proof.
  unfold E. rewrite (selector_spectrum wf (vlevel_inst_wf_any v (strat_subst_wf xs))),
    (proj2 (ceiling_some _ _) (strat_subst_eval xs v)). reflexivity.
Qed.

Lemma up b : crosses J rs b -> at_number E b -> at_number E (S b).
Proof.
  intros [n [v [xs [m [lo hi]]]]] h.
  pose proof (proj2 (concrete xs (J n)) (downward wf lo h)) as p.
  exact (downward wf hi (proj1 (concrete xs v) (activate ok m (strat_subst_wf xs) p))).
Qed.

Theorem rank_exact k :
  at_number E k <-> forall b, b < k -> crosses J rs b.
Proof.
  split.
  - intros h b t. destruct (crossb J K rs b) eqn:g; [now apply (cross_spec ok)|].
    assert (no : ~ crosses J rs b) by (intro p; apply (cross_spec ok) in p; congruence).
    pose proof (barrier ok no h). lia.
  - induction k as [|k ih]; intro f; [exact (at_zero wf)|].
    apply up; [apply f; lia|]. apply ih. intros. apply f. lia.
Qed.

Theorem numerical_iff : numerical E <-> allb J K rs = true.
Proof.
  unfold E. rewrite (numerical_exact wf), (all_spec ok). split.
  - intros h b. exact (proj1 (rank_exact (S b)) (h _) b (le_n _)).
  - intros h j. apply rank_exact. auto.
Qed.

Theorem activation : numerical E -> escapes J rs -> collapsed E.
Proof.
  intros num [n [v [xs [m h]]]].
  destruct (escape_instance h) as [us [i [w [f g]]]].
  assert (p : equal_selectors E 1 (vlevel_inst us (J n))).
  { unfold E. rewrite (selector_spectrum wf (vlevel_inst_wf_any (J n) w)), f.
    exact (proj1 (numerical_exact wf) num i). }
  pose proof (proj1 (selector_spectrum wf (vlevel_inst_wf_any v w))
    (activate ok m w p)) as q. now rewrite g in q.
Qed.

Theorem collapse_exact : collapsed E <-> totalb J K rs = true.
Proof.
  unfold totalb. rewrite andb_true_iff,<-numerical_iff. split.
  - intro h. split.
    + intros G x y T g. exact (@h 0 G x y T g).
    + destruct (escapeb J K rs) eqn:e; [reflexivity|].
      exfalso. refine (trapped ok _ h). intro p. apply (escape_spec ok) in p. congruence.
  - intros [num t]. exact (activation num (proj1 (escape_spec ok) t)).
Qed.

Theorem exact_test W u : vlevel_wf W u ->
  (equal_selectors E W u <-> passes J K rs u = true).
Proof.
  intro w. unfold E,passes. rewrite (selector_spectrum wf w).
  destruct (ceiling u) as [k|]; [|exact collapse_exact].
  fold E. rewrite rank_exact. unfold reaches. rewrite forallb_forall. split.
  - intros h b m. apply in_seq in m. apply (cross_spec ok),h. lia.
  - intros h b m. destruct (Nat.le_gt_cases b (limit rs)).
    + apply (cross_spec ok),h,in_seq. lia.
    + apply persistent; [lia|]. apply (cross_spec ok),h,in_seq. lia.
Qed.
End Exact.

Print Assumptions symbolic_wf.
Print Assumptions symbolic_eval.
Print Assumptions escape_instance.
Print Assumptions concrete.
Print Assumptions up.
Print Assumptions rank_exact.
Print Assumptions numerical_iff.
Print Assumptions activation.
Print Assumptions collapse_exact.
Print Assumptions exact_test.
