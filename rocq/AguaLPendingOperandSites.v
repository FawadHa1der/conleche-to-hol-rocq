(** Lift the execution invariant to Reach. The hidden subgraph is closed
    under calls and cannot invoke either reuse wrapper. Outside that
    subgraph, completed prefixes preserve the high bounds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingLqPath AguaLPendingScratchPool
  AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaCheckerSourceProgram AguaLPendingWorkerGraphCode AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolVisit
  AguaLPendingWorkerLimbSites AguaLPendingHighFlow AguaLPendingHighVisit AguaLPendingHighLeaves
  AguaLPendingLiteralWrappers AguaLPendingLiteralBodies AguaLPendingLiteralSites AguaLPendingTailSites
  AguaLPendingOperandRows AguaLPendingOperandRaw AguaLPendingOperandRouting AguaLPendingOperandFlow.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingLqPath AguaLPendingScratchPool
  AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOperandSites.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module H := AguaLPendingWorkerPoolPayload.
Module E := AguaLPendingWorkerPoolEntry.
Module C := AguaLPendingWorkerPoolCursor.
Module D := AguaLPendingHighFlow.
Module Y := AguaLPendingHighLeaves.
Module L := AguaLPendingWorkerLimbSites.
Module R := AguaLPendingOperandRouting.
Module T := AguaLPendingLiteralWrappers.
Module B := AguaLPendingLiteralBodies.
Module S := AguaLPendingLiteralSites.
Module F := AguaLPendingOperandFlow.
Local Opaque AguaCheckerSourceProgram exec invoke W U run.

Definition Prepared n c s := G.silent c = true \/
  (D.safe c = true /\ H.Bounded (heap s) /\ S.AtFuel n c s).

Lemma hidden f args : D.valid f args = true -> G.hidden f = true.
Proof.
  intro Valid. apply G.leaf_hidden. unfold G.leaf. apply orb_true_iff.
  unfold D.valid in Valid. apply orb_true_iff in Valid as [In|Pool].
  - left. exact (proj1 (proj1 (andb_true_iff _ _) In)).
  - right. exact (proj1 (proj1 (andb_true_iff _ _) Pool)).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : E.node root.
Hypothesis Entry : E.Entry initial.
Hypothesis Input : R.Inputs root initial actual.
Hypothesis Ordinary : G.ordinary root = true.
Hypothesis Outside : B.caller root = false.
Hypothesis Fresh : H.Bounded initial.

Lemma prefix owner k c s mid :
  D.safe c = true -> site owner (Datatypes.S k) c s ->
  H.Bounded (heap s) -> S.AtFuel (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (Normal,mid) -> H.Bounded (heap mid).
Proof.
  intros Safe Path Start Scope Run.
  refine (F.sound _ _ _ _ Root Entry Input (Datatypes.S k) c owner s Normal mid
      Safe Path _ Start Scope).
  rewrite exec_unroll. exact Run.
Qed.

Theorem path owner n c s : site owner n c s -> Prepared n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - right. split;[exact (D.closed _ D.checked _ _ Lookup Ordinary)|].
    split;[exact Fresh|]. unfold S.AtFuel. destruct fuel as [|j]; [exact I|].
    exact (T.usual _ _ _ (B.closed _ B.checked _ _ Lookup (proj1 Root) Outside)).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact (proj1 (proj1 (andb_true_iff _ _) Quiet)).
    + right. apply andb_true_iff in Safe as [A B1]. exact (conj A (conj Start (proj1 Scope))).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact (proj2 (proj1 (andb_true_iff _ _) Quiet)).
    + right. apply andb_true_iff in Safe as [A B1]. split;[exact B1|].
      split; [|exact (proj2 Scope mid Prefix)].
      exact (prefix owner k a s mid A (@First _ _ _ _ _ _ _ _ _ Path)
        Start (proj1 Scope) Prefix).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. apply andb_true_iff in Quiet as [A B1]. destruct value;assumption.
    + right. apply andb_true_iff in Safe as [A B1]. destruct value.
      * exact (conj A (conj Start (proj1 Scope))).
      * exact (conj B1 (conj Start (proj2 Scope))).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. exact (conj Safe (conj Start (T.usual k a s Scope))).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact Quiet.
    + right. split;[exact Safe|]. split;[|exact (F.cycle k test a s mid Scope)].
      exact (prefix owner k a s mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        Start (T.usual k a s Scope) Body).
  - destruct IH as [Quiet|[Safe [Start Scope]]].
    + left. exact (proj2 (G.closed _ G.checked _ _ Lookup) Quiet).
    + cbn [D.safe] in Safe. apply orb_true_iff in Safe as [Go|Other].
      * right. split;[exact (D.closed _ D.checked _ _ Lookup Go)|]. split;[exact Start|].
        exact (F.enter _ _ _ _ Root Entry Input _ _ _ _ _ _ _ _ Path Args Lookup Start).
      * left. exact (proj2 (G.closed _ G.checked _ _ Lookup) (hidden _ _ Other)).
Qed.

Theorem operands : S.Operands root fuel actual initial.
Proof.
  intros owner k outputs f args s values Path Args.
  destruct (path _ _ _ _ Path) as [Quiet|[_ [Start _]]].
  - cbn [G.silent] in Quiet. split;intro Name;subst f;discriminate Quiet.
  - destruct (B.caller f) eqn:Allowed.
    + pose proof (C.path _ _ _ _ _ _ _ _ Root Entry Path) as At.
      inversion At as [c' s' Quiet|c' s' Safe Hot|]; subst.
      * cbn [C.quiet] in Quiet. rewrite (B.visible _ Allowed) in Quiet. discriminate.
      * exact (F.reused _ _ _ _ Root Entry Input _ _ _ _ _ _ _ Path Args Hot Start).
    + split;intro Name;subst f;discriminate Allowed.
Qed.
End Root.

Theorem observed m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  S.Operands "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) /\
  S.Operands "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f).
Proof.
  intros Start Event Flow.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  pose proof (AguaLPendingHighVisit.reset _ _ _ _ _ _ _ _ _ _ Event) as Fresh.
  assert (Infer : S.Operands "infer" (inner f)
      [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s))).
  { refine (operands _ _ _ _ (proj1 E.roots) Initial _ (proj1 G.roots) eq_refl Fresh).
    split;intros Bad;discriminate Bad. }
  split; [exact Infer|].
  pose proof (S.offsets _ _ _ _ (proj1 E.roots) Initial eq_refl Infer) as Offset.
  pose proof (Y.leaves _ _ _ _ (proj1 E.roots) Initial Offset
    (AguaLPendingTailSites.monotone _ _ _ _ (proj1 E.roots) Initial)) as TypeSteps.
  destruct Flow as (_ & _ & _ & _ & First & Rest).
  pose proof (D.end_state _ _ _ _ TypeSteps _ _ (proj1 G.roots) Fresh First) as Mid.
  refine (operands _ _ _ _ (proj2 E.roots) Second _ (proj2 G.roots) eq_refl Mid).
  split;intros Bad;discriminate Bad.
Qed.

Theorem both m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  L.Bounds "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) /\
  L.Bounds "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f).
Proof.
  intros Start Event Flow.
  destruct (observed _ _ _ _ _ _ _ _ _ _ _ Start Event Flow) as [First Second].
  exact (S.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow First Second).
Qed.
End AguaLPendingOperandSites.

Print Assumptions
  AguaLPendingOperandRows.whnf
  AguaLPendingOperandRaw.raw
  AguaLPendingOperandRouting.checked
  AguaLPendingOperandRouting.pair
  AguaLPendingOperandFlow.sound
  AguaLPendingOperandSites.operands
  AguaLPendingOperandSites.observed
  AguaLPendingOperandSites.both.
