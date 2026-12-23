(** The second transformation saves one contraction and also detects
    failure for full beta. The cost formula counts weak-head steps only. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Observe Stuck Guard Halting
  Compatible Strategy Cost.
Import ListNotations Cost.Cost.
Set Implicit Arguments.
Unset Strict Implicit.

Section Target.
Context (E : VEnv) (pat : VPatRel).
Local Abbreviation red := (VWHRed E 0 pat []).
Local Abbreviation target := (counted red).

Lemma apply_cost x u v n : target n u v -> target n (VApp u x) (VApp v x).
Proof.
  induction 1; [constructor|]. apply (tick (VWHR_app x H)). exact IHcounted.
Qed.

Theorem check_cost t n : Arrows.scoped 0 t -> source_time t n ->
  exists m, target m (check_run t) stuck /\ m + 3 * spine t = 7 * n + 2.
Proof.
  intros sc src. destruct (observe_cost sc src) as [k [r eq]].
  exists (k+1). split; [|lia]. apply apply_cost.
  refine (chain (guard_cost E pat (VSort VLZero) r) (once _)).
  exact (@VWHR_beta E 0 pat [] (VForallE (VSort VLZero) (VBVar 0)) (VBVar 0) (VSort VLZero)).
Qed.

Lemma check_deterministic t : Arrows.scoped 0 t ->
  forall a b c, VRTClosure red (check_run t) a -> red a b -> red a c -> b = c.
Proof.
  intros sc a b c reach p q.
  pose proof (stage_free (all_stages sc (VWHRedS_parRedS reach))) as free.
  exact (VWHRed_vpat_empty_determ (pure_head p free) (pure_head q free)).
Qed.

Theorem check_exact t m : Arrows.scoped 0 t ->
  (target m (check_run t) stuck <->
   exists n, source_time t n /\ m + 3 * spine t = 7 * n + 2).
Proof.
  intro sc. split.
  - intro path. destruct (proj1 (hits_fixed (head_between E pat) sc) (forget path))
      as [u [r nf]].
    destruct (measure r) as [n p].
    assert (src : source_time t n) by (now exists u).
    destruct (check_cost sc src) as [k [q eq]].
    exists n. split; [exact src|].
    now rewrite (unique path (@stuck_normal E 0 pat []) (check_deterministic sc) q).
  - intros [n [src eq]]. destruct (check_cost sc src) as [k [q e]].
    replace m with k by lia. exact q.
Qed.

Theorem one_saved t m : Arrows.scoped 0 t ->
  (target m (check_run t) stuck <-> target (S m) (instrument t) stuck).
Proof.
  intro sc. rewrite (check_exact _ sc), (instrument_exact E pat _ sc).
  split; intros [n [h eq]]; exists n; split; [exact h|lia|exact h|lia].
Qed.
End Target.

Print Assumptions apply_cost.
Print Assumptions check_cost.
Print Assumptions check_deterministic.
Print Assumptions check_exact.
Print Assumptions one_saved.
