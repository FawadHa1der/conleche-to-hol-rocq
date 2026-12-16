(** Every reached ordinary intern_sort call now has a readable key.
    This is independent of a lookup hit, a push and all later behavior.
    Adapted from AguaLPendingChildArrayPath. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerLeafEffects AguaLPendingWorkerGraphEffects
  AguaLPendingExprRows AguaLPendingExprFlow AguaLPendingChildRead
  AguaLPendingChildScope AguaLPendingChildLevelSites AguaLPendingChildArrayData
  AguaLPendingChildArrayScope AguaLPendingChildArraySites
  AguaLPendingKeyScope AguaLPendingKeyEntry AguaLPendingKeyFlow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyPath.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingKeyFlow.
Module K := AguaLPendingKeyScope.
Module E := AguaLPendingKeyEntry.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module A := AguaLPendingChildArrayScope.
Local Opaque AguaCheckerSourceProgram U W exec invoke.
Definition Valid owner n c s :=
  (silent c = true /\ K.quiet c = true) \/
  (safe c = true /\ C.Good (heap s) /\ D.At owner n c s /\
   exists Q B R L, A.At owner n c s Q B /\ K.At owner n c s R L).

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Sources : K.Inputs root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.
Hypothesis Root : ordinary root = true.
Hypothesis Outside : A.pass root = true.
Hypothesis Seen : exists y, Observed y initial.
Hypothesis Sorts : AguaLPendingExprRows.Sorts initial.

Lemma prefix owner k c s mid Q B R L :
  safe c = true -> site owner (Datatypes.S k) c s ->
  D.At owner (Datatypes.S k) c s -> A.Scope owner k c s Q B ->
  K.Scope owner k c s R L ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  C.Good (heap s) -> Post (heap s) (heap mid) /\ Q mid /\ R mid.
Proof.
  intros Safe Path Scope Check Keys Run Before.
  assert (Execution : exec P (Datatypes.S k) c s = Ok (Normal,mid)).
  { rewrite exec_unroll. exact Run. }
  exact (F.sound _ _ _ _ Sources Allocate _ _ _ _ _ _ _ _ _ _
    Safe Path Scope Check Keys Before Execution).
Qed.

Lemma hidden_code f fd n s :
  hidden f = true -> lookup P f = Some fd -> Valid f n (body fd) s.
Proof.
  intros Below Find. left. exact (conj (proj2 (closed _ checked _ _ Find) Below)
    (proj2 (K.closed _ K.checked _ _ Find) Below)).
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
    + exists A.Any,A.Any,(K.Tail root),(K.Tail root). split.
      * exact (AguaLPendingChildArraySites.enter _ _ _ _ Root Lookup
          (A.untouched root initial actual Outside)).
      * exact (E.enter _ _ _ (State initial (localsInit actual)) Root Lookup (conj Sorts Seen)).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + left. exact (conj (proj1 (proj1 (andb_true_iff _ _) Quiet))
        (proj1 (proj1 (andb_true_iff _ _) Clear))).
    + apply andb_true_iff in Safe as [Left Right]. right.
      split;[exact Left|]. split;[exact Start|]. split;[exact (proj1 Scope)|].
      exists (fun u => A.Scope owner k b u Q B), B,
        (fun u => K.Scope owner k b u R L), L. exact (conj Check Keys).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + left. exact (conj (proj2 (proj1 (andb_true_iff _ _) Quiet))
        (proj2 (proj1 (andb_true_iff _ _) Clear))).
    + apply andb_true_iff in Safe as [Left Right]. right. split; [exact Right|].
      destruct (prefix owner k a s mid (fun u => A.Scope owner k b u Q B) B
        (fun u => K.Scope owner k b u R L) L Left
        (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) Check Keys Prefix Start)
        as (After & Continue & Next).
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (proj2 Scope mid Prefix (proj1 After)
          (A.supply owner k a s (fun u => A.Scope owner k b u Q B) B Check)).
      * exists Q,B,R,L. exact (conj Continue Next).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + left. apply andb_true_iff in Quiet as [T U]. apply andb_true_iff in Clear as [V W].
      destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [Left Right].
      pose proof (Scope value Guard) as Inner. pose proof (Check value Guard) as Child.
      pose proof (Keys value Guard) as Selected. destruct value.
      * split;[exact Left|]. split;[exact Start|]. split;[exact Inner|].
        exists Q,B,R,L. exact (conj Child Selected).
      * split;[exact Right|]. split;[exact Start|]. split;[exact Inner|].
        exists Q,B,R,L. exact (conj Child Selected).
  - destruct IH as [Quiet|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + left. exact Quiet.
    + right. split;[exact Safe|]. split;[exact Start|]. split.
      * exact (D.loop owner k test a s Scope Guard).
      * destruct Check as (Inv & Init & Next). destruct Keys as (KI & Begin & Step).
        exists Inv,Q,KI,R. exact (conj (proj1 (Next k s Init) Guard) (proj1 (Step k s Begin) Guard)).
  - destruct IH as [Quiet|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + left. exact Quiet.
    + right. split; [exact Safe|]. destruct Check as (Inv & Init & Next).
      destruct Keys as (KI & Begin & Step).
      destruct (prefix owner k a s mid Inv Q KI R Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        (D.loop owner k test a s Scope Guard) (proj1 (Next k s Init) Guard)
        (proj1 (Step k s Begin) Guard) Body Start) as (After & Continue & Later).
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (D.again owner k test a s mid Scope Guard Body).
      * exists Q,B,R,L. destruct k;[exact (conj I I)|]. split.
        -- exists Inv. exact (conj Continue Next).
        -- exists KI. exact (conj Later Step).
  - destruct IH as [[Quiet _]|(Safe & Start & Scope & Q & B & R & L & Check & Keys)].
    + exact (hidden_code _ _ _ _ Quiet Lookup).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. split; [exact (proj1 (closed _ checked _ _ Lookup) Go)|].
        split;[exact Start|]. split.
        -- exact (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
        -- exists A.Any,A.Any,(K.Tail f),(K.Tail f). split.
           ++ exact (AguaLPendingChildArraySites.enter _ _ _ _ Go Lookup (proj1 Check values Args)).
           ++ exact (E.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
      * exact (hidden_code _ _ _ _ (leaf_hidden _ Leaf) Lookup).
Qed.

Theorem readable owner k outputs es s key :
  site owner (Datatypes.S k) (Call outputs "intern_sort" es) s ->
  evalArgs es s = Ok [key] -> AguaLPendingWorkerGraphEffects.Readable (heap s) key.
Proof.
  intros Path Args.
  destruct (path _ _ _ _ Path) as [[_ Clear]|(_ & _ & _ & Q & B & R & L & _ & Keys)].
  - discriminate Clear.
  - exact (proj1 Keys eq_refl _ Args).
Qed.

Theorem keys : AguaLPendingExprFlow.Keys root fuel actual initial.
Proof.
  intros owner k outputs es s key replies t Path Args _ _.
  exact (readable _ _ _ _ _ _ Path Args).
Qed.
End Route.
End AguaLPendingKeyPath.
Print Assumptions AguaLPendingKeyPath.readable AguaLPendingKeyPath.keys.
