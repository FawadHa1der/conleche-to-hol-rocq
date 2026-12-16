(** The scratch reset makes all high slice bounds vacuous. The selective
    iw_reset leaves the count cells alone. The actual successful infer
    call transfers its new high slice bounds to whnf. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls
  AguaLPendingVisits AguaLPendingWorkerOrder AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingGraphBoundary AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolVisit AguaLPendingWorkerPoolPayload AguaLPendingWorkerGraphCode
  AguaLPendingWorkerLimbSites AguaLPendingHighFlow AguaLPendingHighPath AguaLPendingHighLeaves.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls
  AguaLPendingVisits AguaLPendingWorkerOrder AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighVisit.
Local Notation P := AguaCheckerSourceProgram.

Module B := AguaLPendingGraphBoundary.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module G := AguaLPendingWorkerGraphCode.
Module L := AguaLPendingWorkerLimbSites.
Module D := AguaLPendingHighFlow.
Module Y := AguaLPendingHighLeaves.
Module T := AguaLPendingHighPath.

Lemma iw m c :
  AguaLArenaSchema.count (constructorSchema c) (iwResetMemory m) (W 1) =
    AguaLArenaSchema.count (constructorSchema c) m (W 1).
Proof.
  unfold AguaLArenaSchema.count,iwResetMemory. apply read_word_set64_index.
  intro Eq. apply (f_equal U) in Eq. destruct c;vm_compute in Eq;discriminate.
Qed.
Lemma empty k s vs t :
  invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  forall c, AguaLArenaSchema.count (constructorSchema c) (iwResetMemory (heap t)) (W 1) = W 0.
Proof.
  intros Enter c. destruct (B.entry _ _ _ _ Enter) as [Room Frame].
  rewrite iw,(read_frame_count _ _ _ (B.stores _ _ Frame c) (W 1) eq_refl).
  exact (B.reset_empty _ _ _ Room).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U iwResetMemory.

Theorem reset m count last j pc v g k s t :
  Visit m count last j pc v g k s t -> H.Bounded (iwResetMemory (heap s)).
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
    Header & Prefix & Check & Enter & First & Third & Place & Rest).
  pose proof (empty _ _ _ _ Enter) as Zero. rewrite Place.
  change (H.Bounded (iwResetMemory (heap entered))).
  split;intros i Live;rewrite Zero in Live;change (U i < 0) in Live;
    pose proof (U_range i);lia.
Qed.

Definition Inputs root fuel args m :=
  Y.Offsets root fuel args m /\ Y.Monotone root fuel args m.

Lemma leaves root fuel args m :
  E.node root -> E.Entry m -> Inputs root fuel args m -> D.Leaves root fuel args m.
Proof.
  intros Node Entry [Offsets Monotone].
  exact (Y.leaves _ _ _ _ Node Entry Offsets Monotone).
Qed.

Theorem both m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  L.Bounds "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) /\
  L.Bounds "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f).
Proof.
  intros Start Event Flow Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  pose proof (reset _ _ _ _ _ _ _ _ _ _ Event) as Fresh.
  pose proof (leaves _ _ _ _ (proj1 E.roots) Initial Infer) as TypeSteps.
  pose proof (leaves _ _ _ _ (proj2 E.roots) Second Whnf) as NormalSteps.
  destruct Flow as (_ & _ & _ & _ & First & Rest).
  pose proof (D.end_state _ _ _ _ TypeSteps _ _ (proj1 G.roots) Fresh First) as Mid.
  exact (conj (T.sites _ _ _ _ (proj1 E.roots) Initial (proj1 G.roots) Fresh TypeSteps)
    (T.sites _ _ _ _ (proj2 E.roots) Second (proj2 G.roots) Mid NormalSteps)).
Qed.

Theorem payloads root fuel args m :
  E.node root -> E.Entry m -> L.Bounds root fuel args m -> L.Remainder root fuel args m ->
  H.Bounds root fuel args m /\ H.Arithmetic root fuel args m.
Proof.
  intros Node Entry Bound Left. split;[|exact (L.arithmetic _ _ _ _ Node Entry Bound Left)].
  intros owner k outputs f actual s values replies t Pool Short Path Args Run.
  exact (Bound _ _ _ _ _ _ _ _ _ Pool Path Args Run).
Qed.
End AguaLPendingHighVisit.

Print Assumptions
  AguaLPendingHighFlow.sound
  AguaLPendingHighFlow.end_state
  AguaLPendingHighLeaves.leaves
  AguaLPendingHighPath.sites
  AguaLPendingHighPath.bounds
  AguaLPendingHighVisit.reset
  AguaLPendingHighVisit.both
  AguaLPendingHighVisit.payloads.
