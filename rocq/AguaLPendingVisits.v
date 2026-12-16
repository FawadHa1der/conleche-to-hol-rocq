(** A successful check_value_group call between two fragments of
    the same ordered traversal. The prefix identifies the input heap
    of scratch_enter. The suffix starts from the output of scratch_drop. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLArenaHandleBitOps
  AguaLPendingDecode AguaLPendingRange AguaLPendingItem AguaLPendingPhaseB
  AguaLPendingReads AguaLPendingPool AguaLPendingSyntax AguaLPendingRichQueue
  AguaLPendingValueCalls AguaLPendingWorker AguaLPreparedSourceRows
  SourceCheckerSplit CachedPending AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLArenaHandleBitOps
  AguaLPendingDecode AguaLPendingRange AguaLPendingItem AguaLPendingPhaseB
  AguaLPendingReads AguaLPendingSyntax AguaLPendingRichQueue
  AguaLPendingValueCalls AguaLPendingWorker AguaLPreparedSourceRows.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingVisits.

Local Opaque AguaCheckerSourceProgram exec invoke W U mul add decVG decPend
  pendingState preparedDecls CachedPending.fresh.

Theorem cut tag lo hi initial final j :
  Ordered tag lo hi initial final -> lo <= j < hi ->
  (Z.of_nat j < 4611686018427387904)%Z /\
  exists fuel start returned middle,
    Ordered tag lo j initial (heap start) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "check_pending" [W (Z.of_nat j);tag] start = Ok (returned,middle) /\
    Ordered tag (Datatypes.S j) hi (heap middle) final.
Proof.
  intro Order. induction Order as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - lia.
  - intro Inside. destruct (Nat.eq_dec j index) as [Same|Other].
    + subst j. split; [exact Small|].
      exists fuel,start,returned,middle. split; [rewrite Heap; constructor|exact (conj Item Tail)].
    + destruct (IH ltac:(lia)) as (Room & k & s & vs & t & Prefix & Call & Suffix).
      split; [exact Room|]. exists k,s,vs,t. split; [|exact (conj Call Suffix)].
      exact (AguaLPendingRange.next tag index j initial fuel start returned middle (heap s)
        ltac:(lia) Small Heap Item Prefix).
Qed.

Definition Visit m count last j pc v g k s t :=
  exists tag start middle evs entered dvs dropped,
    ld64 m (tier0 240) (W 3) = Ok tag /\
    Ordered tag 0 j (heap (pendingState m count)) (heap start) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)))
      "check_pending" [W (Z.of_nat j);tag] start = Ok ([W 0],middle) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
      "scratch_enter" [] (State (heap start) (localsInit [W (Z.of_nat j);tag])) = Ok (evs,entered) /\
    ld64 (heap entered) (tier0 137) (mul (W 3) (W (Z.of_nat j))) = Ok g /\
    ld64 (heap entered) (tier0 137) (add (mul (W 3) (W (Z.of_nat j))) (W 2)) = Ok v /\
    s = setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v /\
    Z.to_nat (U v) = vis pc /\
    records (heap s) = records m /\ erecP (heap s) = erecP m /\
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
      "check_value_group" [v;g] s = Ok ([W 0],t) /\
    Trace k v g (vg pc) (heap s) (heap t) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
      "scratch_drop" [] (setLocs t [4] [W 0]) = Ok (dvs,dropped) /\
    heap middle = heap dropped /\
    Ordered tag (Datatypes.S j) (Z.to_nat (U count)) (heap middle) last.

Theorem visit m count last j pc :
  PendingRun m count last -> j < Z.to_nat (U count) -> decPend m j = Some pc ->
  exists v g k s t, Visit m count last j pc v g k s t.
Proof.
  intros (budget & tag & returned & finished & _ & Header & Go & ->) Inside Dec.
  destruct (cut _ _ _ _ _ j (proj2 (complete _ _ _ _ _ _ Go)) ltac:(lia))
    as (Small & fuel & start & values & middle & Prefix & Pending & Suffix).
  destruct (all_reads _ _ _ _ _ Prefix) as (Array & Pool & _).
  rewrite entry_records in Array. rewrite AguaLPendingPool.entry_pool in Pool.
  destruct (item_exact _ _ _ _ _ _ Pending) as
    (Result & _ & n & Fuel & Guard & evs & entered & g & v & cvs & checkedState & dvs & dropped &
      Enter & First & Third & Call & Drop & Done).
  pose proof (preserves "scratch_enter" _ _ _ _ _ eq_refl Enter) as Frame.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.enter Enter) as Stable.
  cbn [heap] in Frame, Stable. rewrite Array in Frame. rewrite Pool in Stable.
  assert (Index : U (W (Z.of_nat j)) = Z.of_nat j)
    by (apply word_constant_value; unfold wordModulus; lia).
  destruct (addresses _ Guard) as [Base High]. rewrite Index in Base,High.
  pose proof (observed (heap entered) (mul (W 3) (W (Z.of_nat j))) g (3*j) ltac:(rewrite Base; lia) First) as Handle.
  pose proof (observed (heap entered) (add (mul (W 3) (W (Z.of_nat j))) (W 2)) v (3*j+2) ltac:(rewrite High; lia) Third) as Visibility.
  rewrite Frame in Handle,Visibility. unfold records in Handle,Visibility.
  destruct (proj1 (decPend_spec m j pc) Dec) as (g' & i & v' & G & _ & V & Group & _ & Vis).
  rewrite Handle in G. rewrite Visibility in V.
  injection G as SameG. injection V as SameV. subst g' v'.
  rewrite <- Stable in Group.
  set (s := setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) in *.
  change (decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc)) in Group.
  destruct (AguaLPendingValueCalls.check n v g (vg pc) s cvs checkedState Group Call)
    as (Replies & k & Subfuel & Steps).
  subst values fuel cvs n. exists v,g,k,s,checkedState.
  exists tag,start,middle,evs,entered,dvs,dropped.
  split; [exact Header|]. split; [exact Prefix|]. split; [exact Pending|]. split; [exact Enter|].
  split; [exact First|]. split; [exact Third|]. split; [reflexivity|]. split; [exact Vis|].
  split; [exact Frame|]. split; [exact Stable|]. split; [exact Group|]. split; [exact Call|].
  split; [exact Steps|]. split; [exact Drop|]. exact (conj Done Suffix).
Qed.

Lemma visit_fresh m count last j pc v g k s t mode fe entry :
  Visit m count last j pc v g k s t ->
  SourceCheckerSplit.kind (CachedPending.group entry) = rich_kind (vgKind (vg pc)) ->
  Services mode fe entry pc v g k (heap s) ->
  CachedPending.fresh mode fe entry = inr tt.
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Steps & _) Kind
    (R & E & L & Start & Ops).
  exact (simulate R E L mode fe entry k v g (vg pc) (heap s) (heap t) Kind Start Ops Steps).
Qed.

Theorem walk input m count queue last user entries mode fe :
  QueueSyntax input m count queue -> PendingRun m count last ->
  aligned (preparedDecls user) queue entries ->
  (forall j pc entry v g k s t, j < List.length queue ->
    nth_error queue j = Some pc -> nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Visit m count last j pc v g k s t ->
    Services mode fe entry pc v g k (heap s)) ->
  CachedPending.walk mode fe entries = inr tt.
Proof.
  intros Syntax Run Align LocalStep.
  apply (AguaLPendingRichQueue.walk input m count queue last user entries mode fe Syntax Run Align).
  intros j pc entry Inside Here There Position _.
  destruct Syntax as (parsed & levels & start & raw & _ & _ & _ & Len & Each).
  pose proof (Each j Inside) as At. cbv beta zeta in At.
  rewrite (nth_error_nth _ _ defaultPending Here) in At.
  destruct At as (d & declaration & ptr & vis & _ & _ & _ & _ & _ & _ & _ & _ & Dec & _).
  destruct (visit m count last j pc Run ltac:(rewrite <- Len; exact Inside) Dec)
    as (v & g & k & s & t & Event).
  apply (visit_fresh m count last j pc v g k s t mode fe entry Event).
  - destruct Position as (decl & grp & _ & _ & Kind & ->). exact Kind.
  - exact (LocalStep _ _ _ _ _ _ _ _ Inside Here There Position Event).
Qed.
End AguaLPendingVisits.
Print Assumptions AguaLPendingVisits.cut.
Print Assumptions AguaLPendingVisits.visit.
Print Assumptions AguaLPendingVisits.walk.
