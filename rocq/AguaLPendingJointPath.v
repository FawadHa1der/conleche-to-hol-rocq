(** Propagate cache and sort-key evidence through actual reachable
    prefixes. The successful infer execution also produces the input
    cache for whnf, so only one initial Table is required. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerLeafEffects AguaLPendingWorkerGraphEffects
  AguaLPendingExprRows AguaLPendingExprFlow AguaLPendingChildRead
  AguaLPendingChildScope AguaLPendingChildLevelSites AguaLPendingChildArrayData
  AguaLPendingChildArrayScope AguaLPendingChildArraySites
  AguaLPendingKeyScope AguaLPendingKeyEntry AguaLPendingJointScope AguaLPendingJointFlow
  AguaLEnvPromoteCv AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingJointPath.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingJointFlow.
Module K := AguaLPendingKeyScope.
Module J := AguaLPendingJointScope.
Module E := AguaLPendingKeyEntry.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module A := AguaLPendingChildArrayScope.
Local Opaque AguaCheckerSourceProgram U W exec invoke.
Definition Valid owner n c s :=
  (silent c = true /\ K.quiet c = true) \/
  (safe c = true /\ C.Good (heap s) /\ D.At owner n c s /\ J.Info owner n c s /\
   exists Q B R L, A.At owner n c s Q B /\ K.At owner n c s R L).

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Sources : J.Names root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.
Hypothesis Root : ordinary root = true.
Hypothesis Outside : A.pass root = true.
Hypothesis Seen : exists y, Observed y initial.
Hypothesis Sorts : AguaLPendingExprRows.Sorts initial.
Hypothesis Initial : J.R.Table initial.

Lemma prefix owner k c s mid Q B R L :
  safe c = true -> site owner (Datatypes.S k) c s ->
  D.At owner (Datatypes.S k) c s -> A.Scope owner k c s Q B ->
  K.Scope owner k c s R L -> J.Info owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  C.Good (heap s) -> Post (heap s) (heap mid) /\ J.Table owner (heap mid) /\
  J.Complete (Datatypes.S k) c s mid /\ Q mid /\ R mid.
Proof.
  intros Safe Path Scope Check Keys Info Run Before.
  assert (Execution : exec P (Datatypes.S k) c s = Ok (Normal,mid)).
  { rewrite exec_unroll. exact Run. }
  exact (F.sound _ _ _ _ Sources Allocate _ _ _ _ _ _ _ _ _ _
    Safe Path Scope Check Keys Info Before Execution).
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
    + split;[exact (J.enter _ _ _ (State initial (localsInit actual)) Root Lookup Initial)|].
      exists A.Any,A.Any,(K.Tail root),(K.Tail root). split.
      * exact (AguaLPendingChildArraySites.enter _ _ _ _ Root Lookup
          (A.untouched root initial actual Outside)).
      * exact (E.enter _ _ _ (State initial (localsInit actual)) Root Lookup (conj Sorts Seen)).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + left. exact (conj (proj1 (proj1 (andb_true_iff _ _) Quiet))
        (proj1 (proj1 (andb_true_iff _ _) Clear))).
    + apply andb_true_iff in Safe as [Left Right]. right.
      split;[exact Left|]. split;[exact Start|]. split;[exact (proj1 Scope)|].
      split;[exact (J.first _ _ _ _ _ Info)|].
      exists (fun u => A.Scope owner k b u Q B), B,
        (fun u => K.Scope owner k b u R L), L. exact (conj Check Keys).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + left. exact (conj (proj2 (proj1 (andb_true_iff _ _) Quiet))
        (proj2 (proj1 (andb_true_iff _ _) Clear))).
    + apply andb_true_iff in Safe as [Left Right]. right. split; [exact Right|].
      destruct (prefix owner k a s mid (fun u => A.Scope owner k b u Q B) B
        (fun u => K.Scope owner k b u R L) L Left
        (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) Check Keys (J.first _ _ _ _ _ Info) Prefix Start)
        as (After & Store & Completed & Continue & Next).
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (proj2 Scope mid Prefix (proj1 After)
          (A.supply owner k a s (fun u => A.Scope owner k b u Q B) B Check)).
      * split;[exact (J.second _ _ _ _ _ _ Info Prefix Store Completed)|].
        exists Q,B,R,L. exact (conj Continue Next).
  - destruct IH as [[Quiet Clear]|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + left. apply andb_true_iff in Quiet as [T U]. apply andb_true_iff in Clear as [V W].
      destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [Left Right].
      pose proof (Scope value Guard) as Inner. pose proof (Check value Guard) as Child.
      pose proof (Keys value Guard) as Selected.
      pose proof (J.branch _ _ _ _ _ _ _ Info Guard) as BranchInfo. destruct value.
      * split;[exact Left|]. split;[exact Start|]. split;[exact Inner|].
        split;[exact BranchInfo|]. exists Q,B,R,L. exact (conj Child Selected).
      * split;[exact Right|]. split;[exact Start|]. split;[exact Inner|].
        split;[exact BranchInfo|]. exists Q,B,R,L. exact (conj Child Selected).
  - destruct IH as [Quiet|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + left. exact Quiet.
    + right. split;[exact Safe|]. split;[exact Start|]. split.
      * exact (D.loop owner k test a s Scope Guard).
      * split;[exact (J.loop _ _ _ _ _ Info)|].
        destruct Check as (Inv & Init & Next). destruct Keys as (KI & Begin & Step).
        exists Inv,Q,KI,R. exact (conj (proj1 (Next k s Init) Guard) (proj1 (Step k s Begin) Guard)).
  - destruct IH as [Quiet|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + left. exact Quiet.
    + right. split; [exact Safe|]. destruct Check as (Inv & Init & Next).
      destruct Keys as (KI & Begin & Step).
      destruct (prefix owner k a s mid Inv Q KI R Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        (D.loop owner k test a s Scope Guard) (proj1 (Next k s Init) Guard)
        (proj1 (Step k s Begin) Guard) (J.loop _ _ _ _ _ Info) Body Start)
        as (After & Store & _ & Continue & Later).
      split;[exact (proj1 (proj1 After))|]. split.
      * exact (D.again owner k test a s mid Scope Guard Body).
      * split;[exact (J.again _ _ _ _ _ _ Info Store)|].
        exists Q,B,R,L. destruct k;[exact (conj I I)|]. split.
        -- exists Inv. exact (conj Continue Next).
        -- exists KI. exact (conj Later Step).
  - destruct IH as [[Quiet _]|(Safe & Start & Scope & Info & Q & B & R & L & Check & Keys)].
    + exact (hidden_code _ _ _ _ Quiet Lookup).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. split; [exact (proj1 (closed _ checked _ _ Lookup) Go)|].
        split;[exact Start|]. split.
        -- exact (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
        -- split;[exact (J.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup
             (J.available _ _ _ _ _ _ Info))|].
           exists A.Any,A.Any,(K.Tail f),(K.Tail f). split.
           ++ exact (AguaLPendingChildArraySites.enter _ _ _ _ Go Lookup (proj1 Check values Args)).
           ++ exact (E.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Start).
      * exact (hidden_code _ _ _ _ (leaf_hidden _ Leaf) Lookup).
Qed.

Theorem readable owner k outputs es s key :
  site owner (Datatypes.S k) (Call outputs "intern_sort" es) s ->
  evalArgs es s = Ok [key] -> AguaLPendingWorkerGraphEffects.Readable (heap s) key.
Proof.
  intros Path Args.
  destruct (path _ _ _ _ Path) as [[_ Clear]|(_ & _ & _ & _ & Q & B & R & L & _ & Keys)].
  - discriminate Clear.
  - exact (proj1 Keys eq_refl _ Args).
Qed.

Theorem keys : AguaLPendingExprFlow.Keys root fuel actual initial.
Proof.
  intros owner k outputs es s key replies t Path Args _ _.
  exact (readable _ _ _ _ _ _ Path Args).
Qed.

Theorem final vs t : J.M.modifies root = false ->
  run P fuel root actual initial = Ok (vs,t) -> J.R.Table t.
Proof.
  intros Unchanged Run.
  pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Invoke.
  unfold invoke in Invoke. destruct (lookup P root) as [fd|] eqn:Lookup;[|discriminate].
  destruct (AguaLBceLoads.bind_ok Invoke) as [[flag u] [Body End]].
  assert (Last : heap u = t).
  { injection End as Replies Final. exact Final. }
  pose proof (@Begin root fuel actual initial fd Lookup) as Start.
  pose proof (conj Sorts Seen) as Good.
  destruct (F.sound _ _ _ _ Sources Allocate fuel (body fd) root
    (State initial (localsInit actual)) flag u A.Any A.Any (K.Tail root) (K.Tail root)
    (proj1 (closed _ checked _ _ Lookup) Root) Start
    (AguaLPendingChildLevelSites.enter _ _ _ (State initial (localsInit actual)) Root Lookup Good)
    (AguaLPendingChildArraySites.enter _ _ _ _ Root Lookup (A.untouched root initial actual Outside))
    (E.enter _ _ _ (State initial (localsInit actual)) Root Lookup Good)
    (J.enter _ _ _ (State initial (localsInit actual)) Root Lookup Initial) Good Body)
    as (_ & Table & _). rewrite <- Last. exact (Table Unchanged).
Qed.
End Route.
End AguaLPendingJointPath.
Print Assumptions AguaLPendingJointPath.readable AguaLPendingJointPath.keys AguaLPendingJointPath.final.
