(** Two substitutions decide how extra universe variables can affect
    a shared index. Sample with all extras at 1. Separately freeze
    the index at 1 and send all extras to the same free variable. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel TypingLemmas.
From Joint Require Import Spectrum StratPositive StratClosed FibreLevel JoinLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition sample k v := vlevel_inst (VLParam 0 :: repeat one k) v.
Definition probe k v := vlevel_inst (one :: repeat (VLParam 0) k) v.
Definition free k v := ceiling (probe k v) = None.
Definition ignores k v :=
  forall x xs, vlevel_eval (x::xs) v = vlevel_eval (x::repeat 1 k) v.

Lemma many_wf W u k : vlevel_wf W u -> Forall (vlevel_wf W) (repeat u k).
Proof. intro w. induction k; constructor; assumption. Qed.

Lemma sample_wf k v : vlevel_wf 1 (sample k v).
Proof.
  apply vlevel_inst_wf_any. constructor; [exact (le_n 1)|apply many_wf; exact I].
Qed.

Lemma probe_wf k v : vlevel_wf 1 (probe k v).
Proof.
  apply vlevel_inst_wf_any. constructor; [exact I|apply many_wf; exact (le_n 1)].
Qed.

Lemma sample_eval k v x :
  vlevel_eval [x] (sample k v) = vlevel_eval (x::repeat 1 k) v.
Proof. unfold sample. rewrite vlevel_inst_eval. cbn [map]. rewrite map_repeat. reflexivity. Qed.

Lemma probe_eval k v x :
  vlevel_eval [x] (probe k v) = vlevel_eval (1::repeat x k) v.
Proof. unfold probe. rewrite vlevel_inst_eval. cbn [map]. rewrite map_repeat. reflexivity. Qed.

Lemma stuck_zero k v : vlevel_wf (S k) v ->
  vlevel_eval (0::repeat 1 k) v = 0 -> forall xs, vlevel_eval (0::xs) v = 0.
Proof.
  induction v as [|v ih|v ih w jh|v ih w jh|[|i]];
    cbn [vlevel_wf vlevel_eval nth]; intros wf h xs; try reflexivity; try discriminate.
  - rewrite (ih (proj1 wf) ltac:(lia)), (jh (proj2 wf) ltac:(lia)). reflexivity.
  - assert (z : vlevel_eval (0::repeat 1 k) w = 0).
    { unfold vlevel_imax_nat in h. destruct (vlevel_eval (0::repeat 1 k) w); lia. }
    now rewrite (jh (proj2 wf) z).
  - rewrite nth_repeat_lt in h by lia. discriminate.
Qed.

(** A bounded probe forces total independence of the extra variables,
    including at zero. The imax guard may mask an arbitrary subtree
    only when it is identically zero on the full telescope. *)
Theorem freeze k v : vlevel_wf (S k) v -> ~ free k v -> ignores k v.
Proof.
  unfold free,probe. induction v as [|v ih|v ih w jh|v ih w jh|[|i]];
    cbn [vlevel_wf vlevel_inst ceiling nth]; intros wf h x xs; cbn [vlevel_eval nth];
    try reflexivity.
  - rewrite (ih wf); [reflexivity|]. intros e. now rewrite e in h.
  - pose proof (ih (proj1 wf) ltac:(intro e; now rewrite e in h) x xs) as a.
    rewrite a, (jh (proj2 wf)); [reflexivity|].
    intro e. rewrite e in h.
    destruct (ceiling (vlevel_inst (one::repeat (VLParam 0) k) v)); contradiction.
  - destruct (ceiling (vlevel_inst (one::repeat (VLParam 0) k) w)) as [[|j]|] eqn:q;
      [| |contradiction].
    + assert (at1 : vlevel_eval (repeat 1 (S k)) w = 0).
      { change (vlevel_eval (1::repeat 1 k) w = 0).
        rewrite <- probe_eval. exact ((proj1 (ceiling_some _ _) q) [1]). }
      pose proof (strat_rank_zero (proj2 wf) at1) as all.
      now rewrite !all.
    + rewrite (ih (proj1 wf)), (jh (proj2 wf)); [reflexivity|congruence|].
      intro e. now rewrite e in h.
  - rewrite nth_repeat_lt in h by lia. contradiction.
Qed.

Theorem free_iff k v : vlevel_wf (S k) v -> (free k v <-> ~ ignores k v).
Proof.
  intro wf. split.
  - intros h ig. apply ceiling_none in h.
    destruct (h (S (vlevel_eval (1::repeat 1 k) v))) as [ls hi].
    unfold probe in hi. rewrite vlevel_inst_eval in hi. cbn [map] in hi.
    rewrite (ig (vlevel_eval ls one) (map (vlevel_eval ls) (repeat (VLParam 0) k))) in hi.
    cbn [one vlevel_eval] in hi. lia.
  - intro h. unfold free. destruct (ceiling (probe k v)) eqn:q; [|reflexivity].
    exfalso. apply h. apply (freeze wf). unfold free. congruence.
Qed.

Lemma uniform k v u us : ignores k v ->
  vlevel_equiv (vlevel_inst (u::us) v) (vlevel_inst [u] (sample k v)).
Proof.
  intros ig ls. rewrite !vlevel_inst_eval. cbn [map]. rewrite sample_eval. apply ig.
Qed.

Print Assumptions many_wf.
Print Assumptions sample_wf.
Print Assumptions probe_wf.
Print Assumptions sample_eval.
Print Assumptions probe_eval.
Print Assumptions stuck_zero.
Print Assumptions freeze.
Print Assumptions free_iff.
Print Assumptions uniform.
