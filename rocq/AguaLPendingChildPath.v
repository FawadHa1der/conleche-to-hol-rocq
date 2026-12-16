(** Recover all three child families on the actual prefix relation,
    including descent into nested calls and iteration at smaller fuel.
    Hidden procedures have no direct child sites, even in failed runs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerLeafEffects AguaLPendingWorkerInterns
  AguaLPendingWorkerLevelSites AguaLPendingExprRows AguaLPendingExprFlow
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingChildLevelSites AguaLPendingChildFlow
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildPath.
Local Notation P := AguaCheckerSourceProgram.
Module S := AguaLPendingWorkerLevelSites.
Module F := AguaLPendingChildFlow.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Local Opaque AguaCheckerSourceProgram U W exec invoke.

Definition Valid owner n c s :=
  (silent c = true /\ S.free c = true) \/
  (safe c = true /\ C.Good (heap s) /\ D.At owner n c s).

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Keys : AguaLPendingExprFlow.Keys root fuel actual initial.
Hypothesis Fields : D.Arrays root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.
Hypothesis Root : ordinary root = true.
Hypothesis Seen : exists y, Observed y initial.
Hypothesis Sorts : AguaLPendingExprRows.Sorts initial.

Lemma prefix owner k c s mid :
  safe c = true -> site owner (Datatypes.S k) c s ->
  D.At owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  C.Good (heap s) -> C.Post (heap s) (heap mid).
Proof.
  intros Safe Path Scope Run Before.
  assert (Execution : exec P (Datatypes.S k) c s = Ok (Normal,mid)).
  { rewrite exec_unroll. exact Run. }
  exact (F.sound _ _ _ _ Keys Fields Allocate _ _ _ _ _ _ Safe Path Scope Execution Before).
Qed.

Lemma hidden_code f fd owner n s :
  hidden f = true -> lookup P f = Some fd -> Valid owner n (body fd) s.
Proof.
  intros Below Find. left.
  exact (conj (proj2 (closed _ checked _ _ Find) Below)
              (proj2 (S.closed _ S.checked _ _ Find) Below)).
Qed.

Theorem path owner n c s : site owner n c s -> Valid owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - right. split;[exact (proj1 (closed _ checked _ _ Lookup) Root)|].
    split;[exact (conj Sorts Seen)|].
    exact (AguaLPendingChildLevelSites.enter _ _ _ (State initial (localsInit actual))
      Root Lookup (conj Sorts Seen)).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. exact (conj (proj1 (proj1 (andb_true_iff _ _) Quiet))
                         (proj1 (proj1 (andb_true_iff _ _) Free))).
    + apply andb_true_iff in Safe as [A B]. right.
      exact (conj A (conj Start (proj1 Scope))).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. exact (conj (proj2 (proj1 (andb_true_iff _ _) Quiet))
                         (proj2 (proj1 (andb_true_iff _ _) Free))).
    + apply andb_true_iff in Safe as [A B]. right. split; [exact B|].
      pose proof (@First _ _ _ _ _ _ _ _ _ Path) as Before.
      pose proof (prefix _ _ _ _ _ A Before (proj1 Scope) Prefix Start) as After.
      exact (conj (proj1 After)
        (proj2 Scope mid Prefix After (D.supply _ _ _ _ _ _ _ _ Fields Before))).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. apply andb_true_iff in Quiet as [A B]. apply andb_true_iff in Free as [C D].
      destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [A B].
      pose proof (Scope value Guard) as Inner. destruct value.
      * exact (conj A (conj Start Inner)).
      * exact (conj B (conj Start Inner)).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. exact (conj Safe (conj Start (D.loop owner k test a s Scope Guard))).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. split; [exact Safe|]. split; [|exact (D.again owner k test a s mid Scope Guard Body)].
      exact (proj1 (prefix owner k a s mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        (D.loop owner k test a s Scope Guard) Body Start)).
  - destruct IH as [[Quiet _]|[Safe [Start Scope]]].
    + exact (hidden_code _ _ _ _ _ Quiet Lookup).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. split; [exact (proj1 (closed _ checked _ _ Lookup) Go)|].
        split;[exact Start|].
        exact (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
      * exact (hidden_code _ _ _ _ _ (leaf_hidden _ Leaf) Lookup).
Qed.

Theorem children : AguaLPendingWorkerInterns.Children root fuel actual initial.
Proof.
  intros owner k outputs c args s values replies t Family Path Args Run.
  destruct (path _ _ _ _ Path) as [[_ Free]|[_ [_ Scope]]].
  - destruct Family as [Eq|[Eq|Eq]];subst c;discriminate Free.
  - exact (F.children _ _ _ _ _ _ _ _ _ _ _ _ _ Family Path Args Run Scope).
Qed.
End Route.
End AguaLPendingChildPath.
Print Assumptions AguaLPendingChildPath.children.
