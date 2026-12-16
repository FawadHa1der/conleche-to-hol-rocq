(** Transfer array safety along the actual root-prefix relation.
    Hidden descendants never enter infer_pis_leaf. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerLeafEffects
  AguaLPendingExprRows AguaLPendingExprFlow AguaLPendingChildRead
  AguaLPendingChildScope AguaLPendingChildLevelSites AguaLPendingChildArrayData
  AguaLPendingChildArrayScope AguaLPendingChildArraySites AguaLPendingChildArrayFlow
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArrayPath.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingChildArrayFlow.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module A := AguaLPendingChildArrayScope.
Local Opaque AguaCheckerSourceProgram U W exec invoke.
Definition Valid owner n c s :=
  (silent c = true /\ hidden owner = true) \/
  (safe c = true /\ C.Good (heap s) /\ D.At owner n c s /\ exists Q B, A.At owner n c s Q B).

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Keys : AguaLPendingExprFlow.Keys root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.
Hypothesis Root : ordinary root = true.
Hypothesis Outside : A.pass root = true.
Hypothesis Seen : exists y, Observed y initial.
Hypothesis Sorts : AguaLPendingExprRows.Sorts initial.

Lemma prefix owner k c s mid Q B :
  safe c = true -> site owner (Datatypes.S k) c s ->
  D.At owner (Datatypes.S k) c s -> A.Scope owner k c s Q B ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  C.Good (heap s) -> Post (heap s) (heap mid) /\ Q mid.
Proof.
  intros Safe Path Scope Check Run Before.
  assert (Execution : exec P (Datatypes.S k) c s = Ok (Normal,mid)).
  { rewrite exec_unroll. exact Run. }
  exact (F.sound _ _ _ _ Keys Allocate _ _ _ _ _ _ _ _ Safe Path Scope Check Before Execution).
Qed.

Lemma hidden_code f fd n s :
  hidden f = true -> lookup P f = Some fd -> Valid f n (body fd) s.
Proof.
  intros Below Find. left. exact (conj (proj2 (closed _ checked _ _ Find) Below) Below).
Qed.

Theorem path owner n c s : site owner n c s -> Valid owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - right. split;[exact (proj1 (closed _ checked _ _ Lookup) Root)|].
    split;[exact (conj Sorts Seen)|]. split.
    + exact (AguaLPendingChildLevelSites.enter _ _ _ (State initial (localsInit actual))
        Root Lookup (conj Sorts Seen)).
    + exists A.Any,A.Any. exact (AguaLPendingChildArraySites.enter _ _ _ _ Root Lookup
        (A.untouched root initial actual Outside)).
  - destruct IH as [[Quiet Hidden]|(Safe & Start & Scope & Q & B & Check)].
    + left. exact (conj (proj1 (proj1 (andb_true_iff _ _) Quiet)) Hidden).
    + apply andb_true_iff in Safe as [Left Right]. right.
      split;[exact Left|]. split;[exact Start|]. split;[exact (proj1 Scope)|].
      exists (fun u => A.Scope owner k b u Q B), B. exact Check.
  - destruct IH as [[Quiet Hidden]|(Safe & Start & Scope & Q & B & Check)].
    + left. exact (conj (proj2 (proj1 (andb_true_iff _ _) Quiet)) Hidden).
    + apply andb_true_iff in Safe as [Left Right]. right. split; [exact Right|].
      destruct (prefix owner k a s mid (fun u => A.Scope owner k b u Q B) B Left
        (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) Check Prefix Start) as [After Continue].
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (proj2 Scope mid Prefix (proj1 After)
          (A.supply owner k a s (fun u => A.Scope owner k b u Q B) B Check)).
      * exists Q,B. exact Continue.
  - destruct IH as [[Quiet Hidden]|(Safe & Start & Scope & Q & B & Check)].
    + left. apply andb_true_iff in Quiet as [L R]. destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [L R].
      pose proof (Scope value Guard) as Inner. pose proof (Check value Guard) as Child.
      destruct value.
      * split;[exact L|]. split;[exact Start|]. split;[exact Inner|]. exists Q,B. exact Child.
      * split;[exact R|]. split;[exact Start|]. split;[exact Inner|]. exists Q,B. exact Child.
  - destruct IH as [Quiet|(Safe & Start & Scope & Q & B & Check)].
    + left. exact Quiet.
    + right. split;[exact Safe|]. split;[exact Start|]. split.
      * exact (D.loop owner k test a s Scope Guard).
      * destruct Check as (Inv & Init & Next).
        exists Inv,Q. exact (proj1 (Next k s Init) Guard).
  - destruct IH as [Quiet|(Safe & Start & Scope & Q & B & Check)].
    + left. exact Quiet.
    + right. split; [exact Safe|]. destruct Check as (Inv & Init & Next).
      destruct (prefix owner k a s mid Inv Q Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        (D.loop owner k test a s Scope Guard) (proj1 (Next k s Init) Guard) Body Start)
        as [After Continue].
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (D.again owner k test a s mid Scope Guard Body).
      * exists Q,B. destruct k;[exact I|]. exists Inv. exact (conj Continue Next).
  - destruct IH as [[Quiet _]|(Safe & Start & Scope & Q & B & Check)].
    + exact (hidden_code _ _ _ _ Quiet Lookup).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. split; [exact (proj1 (closed _ checked _ _ Lookup) Go)|].
        split;[exact Start|]. split.
        -- exact (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
        -- exists A.Any,A.Any. exact (AguaLPendingChildArraySites.enter _ _ _ _ Go Lookup
             (proj1 Check values Args)).
      * exact (hidden_code _ _ _ _ (leaf_hidden _ Leaf) Lookup).
Qed.

Theorem arrays : D.Arrays root fuel actual initial.
Proof.
  intros k s Path. destruct (path _ _ _ _ Path) as [[_ Hidden]|(_ & _ & _ & Q & B & Check)].
  - discriminate Hidden.
  - exact (proj1 Check eq_refl eq_refl).
Qed.
End Route.
End AguaLPendingChildArrayPath.
Print Assumptions AguaLPendingChildArrayPath.arrays.
