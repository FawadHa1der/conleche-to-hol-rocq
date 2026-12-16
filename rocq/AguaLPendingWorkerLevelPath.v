(** Recover all three child families on the actual prefix relation,
    including descent into nested calls and iteration at smaller fuel.
    Hidden procedures have no direct child sites, even in failed runs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerLeafEffects AguaLPendingWorkerInterns
  AguaLPendingWorkerLevelSites AguaLPendingWorkerLevelFlow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLevelPath.
Local Notation P := AguaCheckerSourceProgram.
Module S := AguaLPendingWorkerLevelSites.
Module F := AguaLPendingWorkerLevelFlow.
Local Opaque AguaCheckerSourceProgram U W exec invoke.

Definition Valid owner n c s :=
  (silent c = true /\ S.free c = true) \/
  (safe c = true /\ (exists y, Observed y (heap s)) /\ S.At owner n c s).

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Read : F.Inputs root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.
Hypothesis Root : ordinary root = true.
Hypothesis Seen : exists y, Observed y initial.

Lemma prefix owner k c s mid :
  safe c = true -> site owner (Datatypes.S k) c s ->
  S.At owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  (exists y, Observed y (heap s)) -> exists y, Observed y (heap mid).
Proof.
  intros Safe Path Scope Run [y Before].
  assert (Execution : exec P (Datatypes.S k) c s = Ok (Normal,mid)).
  { rewrite exec_unroll. exact Run. }
  destruct (F.sound _ _ _ _ Read Allocate _ _ _ _ _ _ Safe Path Scope Execution y Before)
    as (z & After & _). exists z. exact After.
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
    split;[exact Seen|]. destruct Seen as [y Start].
    exact (S.enter _ _ _ (State initial (localsInit actual)) y Root Lookup Start).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. exact (conj (proj1 (proj1 (andb_true_iff _ _) Quiet))
                         (proj1 (proj1 (andb_true_iff _ _) Free))).
    + apply andb_true_iff in Safe as [A B]. right.
      exact (conj A (conj Start (F.head _ _ _ _ _ Scope))).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. exact (conj (proj2 (proj1 (andb_true_iff _ _) Quiet))
                         (proj2 (proj1 (andb_true_iff _ _) Free))).
    + apply andb_true_iff in Safe as [A B]. right. split; [exact B|].
      split; [|exact (F.tail _ _ _ _ _ _ Scope Prefix)].
      exact (prefix _ _ _ _ _ A (@First _ _ _ _ _ _ _ _ _ Path)
        (F.head _ _ _ _ _ Scope) Prefix Start).
  - destruct IH as [[Quiet Free]|[Safe [Start Scope]]].
    + left. apply andb_true_iff in Quiet as [A B]. apply andb_true_iff in Free as [C D].
      destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [A B].
      destruct (F.branch _ _ _ _ _ _ Scope) as [L R]. destruct value.
      * exact (conj A (conj Start L)).
      * exact (conj B (conj Start R)).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. exact (conj Safe (conj Start (F.loop _ _ _ _ _ Scope))).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. split; [exact Safe|]. split; [|exact (F.again _ _ _ _ _ mid Scope)].
      exact (prefix owner k a s mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        (F.loop _ _ _ _ _ Scope) Body Start).
  - destruct IH as [[Quiet _]|[Safe [Start Scope]]].
    + exact (hidden_code _ _ _ _ _ Quiet Lookup).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. split; [exact (proj1 (closed _ checked _ _ Lookup) Go)|].
        split;[exact Start|]. destruct Start as [y View].
        exact (S.enter _ _ _ (State (heap s) (localsInit values)) y Go Lookup View).
      * exact (hidden_code _ _ _ _ _ (leaf_hidden _ Leaf) Lookup).
Qed.

Theorem children : AguaLPendingWorkerInterns.Children root fuel actual initial.
Proof.
  intros owner k outputs c args s values replies t Family Path Args Run.
  destruct (path _ _ _ _ Path) as [[_ Free]|[_ [_ Scope]]].
  - destruct Family as [Eq|[Eq|Eq]];subst c;discriminate Free.
  - exact (F.children _ _ _ _ Read _ _ _ _ _ _ _ _ _ Family Path Args Run Scope).
Qed.
End Route.
End AguaLPendingWorkerLevelPath.
