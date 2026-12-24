(** Two independent active lengths at a single least public fuel.
    One batch at the outer application is visible in the result.
    One under a stuck major leaves the entire batch in the result. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream IndexedDecl IndexedHistory
  StratChain TypedIotaBridge NestedCore NestedPlan NestedStuck IotaRun
  IotaRunTyped WrappedRunPattern WrappedRunSound WrappedRunStuck DebtBatch DebtStuck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition source p n := pack Singleton.prop p (code n).
Definition input p n := bundle prop p (term n).
Definition done := WrappedRunStuck.term 0.

Lemma read_source p n : read [] 1 (source p n) = Some (input p n).
Proof. exact (@reading [] 1 Singleton.prop prop p _ _ (fun _ => eq_refl) (readable n)). Qed.

Theorem cost p n f : whnf f ds [] g (source p n) = timed 4 f (code n).
Proof.
  pose proof (block_ok (single Direct) nil_ok) as form.
  assert (route : plan ds [] g (source p n) (code n) (NestedPlan.beta (last 2))).
  { unfold source,pack. cbn [tower repeat]. apply NestedPlan.batch.
    change (plan ds [] g (core_beta_collect (tower Singleton.prop (S p))
      (repeat (code n) (S p)) []) (code n) (last 2)).
    rewrite collect. exact (@NestedPlan.stop ds [] g (code n) _ (unchanged n) eq_refl eq_refl). }
  rewrite (NestedPlan.public form (block_entries Direct) route (read_source p n)). reflexivity.
Qed.

Lemma first p n : steps (S p) (input p n) (term n).
Proof. exact (DebtBatch.path p (term n) ((fun _ => I) : forall k, vclosedN k prop)). Qed.

Lemma whole p n : steps (S p + S n) (input p n) done.
Proof. exact (compose (first p n) (normalize n)). Qed.

Theorem total E p n k y : steps k (input p n) y -> VWHNF E 0 pat ctx y ->
  k = S p + S n /\ y = done.
Proof.
  intros r h. destruct (residual (first p n) r h) as [l [-> rem]].
  destruct (exact_steps rem h) as [-> ->]. auto.
Qed.

Theorem prefix p n k : steps k (input p n) (term n) <-> k = S p.
Proof.
  split;[intro s|intros ->;apply first].
  pose proof (proj1 (total (compose s (normalize n)) (@terminal venv_empty))) as eq. lia.
Qed.

Theorem suffix E n k y :
  (steps k (term n) y /\ VWHNF E 0 pat ctx y) <-> k = S n /\ y = done.
Proof.
  split;[intros [a b];exact (exact_steps a b)|].
  intros [-> ->]. exact (conj (normalize n) (@terminal E)).
Qed.

(** Simultaneous realizability. The same certified environment and
    well-formed local context work for every pair of positive lengths. *)
Theorem realize :
  attempt 2 Direct true = Accept ds /\
  exists E, rebuild ds = Some E /\ SingletonBridge.sound E /\ VCtxWF E 0 ctx /\
    VWHNF E 0 pat ctx done /\
    forall p n,
      read [] 1 (source p n) = Some (input p n) /\
      read [] 1 (code n) = Some (term n) /\
      (forall f, whnf f ds [] g (source p n) = timed 4 f (code n)) /\
      (forall f, whnf f ds [] g (code n) = timed 3 f (code n)) /\
      VHasType E 0 ctx (input p n) prop /\
      VIsDefEq E 0 ctx (input p n) (term n) prop /\
      VIsDefEq E 0 ctx (term n) done prop /\
      (forall k, steps k (input p n) (term n) <-> k = S p) /\
      (forall k y, steps k (term n) y /\ VWHNF E 0 pat ctx y <-> k = S n /\ y = done).
Proof.
  assert (ok : attempt 2 Direct true = Accept ds) by reflexivity.
  split; [exact ok|].
  destruct (@PrefixMatchBridge.admitted (single Direct) 2 [] [] venv_empty
    [recAt Direct true] ds start ok) as (E & cert & _ & _ & rb & _ & good).
  pose proof (block_ok (single Direct) nil_ok) as form.
  pose proof (block_entries Direct) as hit.
  destruct (recorded form cert hit) as [base [lookup _]].
  assert (valid : VCtxWF E 0 ctx)
    by exact (vctx_cons (G:=[]) I (VHasType_app (tb base _) (strat_bottom_typed _ _ _))).
  exists E. split;[exact rb|]. split;[exact good|]. split;[exact valid|].
  split;[apply terminal|]. intros p n. split;[apply read_source|]. split;[apply readable|].
  split;[apply cost|]. split;[apply threshold|].
  pose proof (DebtStuck.typed base lookup n) as out.
  pose proof (@DebtBatch.typed E 0 prop (VLSucc VLZero) (fun _ => I)
    (fun G => VHasType_sort E 0 G VLZero I) _ _ p out) as src.
  split;[exact src|]. split.
  - exact (preserve form cert hit valid
      (proj2 (WrappedRunPattern.path E 0 ctx _ _) (ex_intro _ _ (first p n))) src).
  - split.
    + exact (preserve form cert hit valid
        (proj2 (WrappedRunPattern.path E 0 ctx _ _) (ex_intro _ _ (normalize n))) out).
    + split;[apply prefix|apply suffix].
Qed.

Print Assumptions read_source.
Print Assumptions cost.
Print Assumptions first.
Print Assumptions whole.
Print Assumptions total.
Print Assumptions prefix.
Print Assumptions suffix.
Print Assumptions realize.
