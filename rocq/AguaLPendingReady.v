(** Recover the exact worker inputs from the same prepared state as the
    installation run. All expression and universe readings in [start]
    are derived. The remaining transfer premise concerns extensions of
    the actual arena graphs, permitting fresh allocations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaNameLevelState AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
  AguaLArenaExprObservation AguaLFrontEightSourceState AguaLFrontTenSourceState
  AguaLFrontAllFileFast AguaLFrontIdGet AguaLFrontDeclRowMeaning AguaLFrontUtf8Syntax
  AguaLPreparedSourceRows AguaLIwReset AguaLInstallationCount AguaLInstallDataFrame
  AguaLEnvRec AguaLErecAllocMeaning AguaLRomNamesPins
  AguaCheckerReservedNameValues AguaCheckerEntryAfterFrontend AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingLoaded AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingOriginRows
  AguaLPendingInstalledFold AguaLPendingCompact AguaLPendingRowPersistent
  AguaLPendingPrepared AguaLPendingLinked AguaLPendingSyntax AguaLPendingRichQueue
  AguaLPendingValueCalls AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth SourceCheckerSplit CachedState CachedPending.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaNameLevelState AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
  AguaLArenaExprObservation AguaLFrontEightSourceState AguaLFrontTenSourceState
  AguaLFrontAllFileFast AguaLFrontIdGet AguaLFrontDeclRowMeaning AguaLFrontUtf8Syntax
  AguaLPreparedSourceRows AguaLIwReset AguaLEnvRec AguaLErecAllocMeaning AguaLRomNamesPins
  AguaLPendingDecode AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingLoaded AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingOriginRows
  AguaLPendingInstalledFold AguaLPendingCompact AguaLPendingRowPersistent
  AguaLPendingPrepared AguaLPendingLinked AguaLPendingSyntax AguaLPendingRichQueue
  AguaLPendingValueCalls AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingVisits.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingReady.

Local Opaque AguaCheckerSourceProgram checkerAfterPreparation abiFuelM exec invoke step
  checkerReservedPrimaryNames marker preparedDecls decPend queueOf U W.

Definition RowsAt levels base ds pc :=
  exists d raw,
    nth_error ds (pos pc) = Some d /\ represents levels base (vg pc) raw d.

Definition Reads levels base h e :=
  exists raw, FullExpressionReadback levels base h raw /\ decodeExpr raw = Some e.

Lemma inputs levels base ds pc entry :
  RowsAt levels base ds pc -> at_position ds pc entry ->
  Reads levels base (type_word (vg pc)) (cv_type (header entry)) /\
  Reads levels base (value_word (vg pc)) (body_expr entry).
Proof.
  intros (d & raw & D & oldHeader & oldBody & richHeader & richBody &
      (_ & _ & ReadType & ReadBody) & _ & DecodeBody & _ & _ & DecodeType & Same)
    (decl & group & At & Of & _ & ->).
  rewrite D in At. injection At as Id. subst decl.
  destruct (vgKind (vg pc)); cbn [same_form] in Same.
  - destruct Same as (hint & _ & Form). subst d.
    cbn [from_declaration] in Of. injection Of as Which. subst group.
    split; [exists (cv_type oldHeader); exact (conj ReadType DecodeType)|
            exists oldBody; exact (conj ReadBody DecodeBody)].
  - destruct Same as [_ Form]. subst d. cbn [from_declaration] in Of.
    injection Of as Which. subst group.
    split; [exists (cv_type oldHeader); exact (conj ReadType DecodeType)|
            exists oldBody; exact (conj ReadBody DecodeBody)].
  - destruct Same as [_ Form]. subst d. cbn [from_declaration] in Of.
    injection Of as Which. subst group.
    split; [exists (cv_type oldHeader); exact (conj ReadType DecodeType)|
            exists oldBody; exact (conj ReadBody DecodeBody)].
Qed.

Lemma start levels base later m ds pc entry (R : mem -> CachedState.CState -> Prop) :
  RowsAt levels base ds pc -> at_position ds pc entry ->
  AguaLPendingReadbackGrowth.Extends levels base later m ->
  R (iwResetMemory m) CachedState.empty ->
  Inv R PhysicalExpr entry (vg pc) (iwResetMemory m) CachedState.empty.
Proof.
  intros Prepared Position Growth Cache.
  destruct (inputs _ _ _ _ _ Prepared Position) as
    [(ty & Ty & RichTy) (body & Body & RichBody)].
  destruct (AguaLPendingReadbackGrowth.observed _ _ _ _ Growth)
    as (names & lists & graph & State & Lists & Graph).
  split; [exact Cache|]. split.
  - exact (after_reset _ _ _ _ _ _ _ _ State Lists Graph
      (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth Ty) RichTy).
  - exact (after_reset _ _ _ _ _ _ _ _ State Lists Graph
      (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth Body) RichBody).
Qed.

Definition Prepared input user levels base m count :=
  exists names lists graph declarations k signal first last,
    Parsed input user /\
    NameLevelState names levels base /\ UniverseListsObserved lists base /\
    ExprObserved graph base /\ SourceRows user levels base declarations /\
    Closed base /\ NamesPinned base (W 1) checkerReservedPrimaryNames /\ pendCount base = 0 /\
    abiFuelM = Datatypes.S k /\ [marker count] = retVal signal /\
    heap first = base /\ heap last = m /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation first = Ok (signal,last).

Lemma prepared input pins m count :
  FrontendZero input pins [marker count] m ->
  exists user levels base, Prepared input user levels base m count.
Proof.
  intros (user & Parse & lines & k & signal & last & first & names & levels & lists &
    graph & persistent & scratch & handles & nh & lh & raw & ds & _ & _ &
    Fuel & Word & Heap & _ & State & _ & _ & Rows & Flag & Pinned & _ & Zero & Rest).
  destruct State as [[Shared _ _ _ _ Columns Expressions _ _ _ _ _] _].
  exists user,levels,(heap first),names,lists,graph,ds,k,signal,
    (setLocs first [2] [W 0]),last.
  split; [exact Parse|]. split; [exact Shared|].
  split; [exact (universe_list_store_observed lists _ (proj1 Columns))|].
  split; [exact Expressions|]. split; [exact Rows|]. split; [exact Flag|].
  split; [exact Pinned|]. split; [exact Zero|]. split; [exact Fuel|]. split; [exact Word|].
  split; [reflexivity|]. exact (conj (eq_sym Heap) Rest).
Qed.

(** Using [Prepared] directly here preserves the identity of the heap
    from which the graph extension will be required. *)
Lemma source input pins user levels base m count j pc :
  Handoff input pins m count ->
  Prepared input user levels base m count ->
  j < Z.to_nat (U count) -> decPend m j = Some pc ->
  RowsAt levels base (preparedDecls user) pc.
Proof.
  intros Hand (names & lists & graph & ds & k & signal & first & last &
    _ & _ & _ & _ & Rows & ClosedAt & _ & Zero & _ & _ & Heap & EndHeap & Run)
    Inside Dec.
  subst base.
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 Rows) Run)
    as (pv & pinned & acc & folded & packed & compacted & Intern & _ & _ & Order & _ & Pack & Last).
  assert (End : m = heap compacted) by (rewrite <- EndHeap,Last; reflexivity).
  assert (Small : PoolSmall (heap folded)).
  { pose proof (handoff_size _ _ _ _ Hand) as Capacity.
    rewrite End in Capacity. exact (prior _ _ _ _ _ _ Pack Capacity). }
  assert (Pool : erecP m = erecP (heap folded)).
  { rewrite End. exact (compact_pool _ _ _ _ _ Pack). }
  assert (Count : pendCount m = Z.to_nat (U count)).
  { unfold pendCount. rewrite (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 Hand)))). reflexivity. }
  pose proof (AguaLInstallDataFrame.preserved _ "intern_all_pins" _ _ _ _ eq_refl Intern) as Frame.
  assert (Bound : (Z.of_nat (List.length (preparedDecls user)) < wordModulus)%Z).
  { rewrite <- (proj1 Rows). exact (proj2 (U_range _)). }
  destruct (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [First _].
  destruct (unchanged_call "par_compact" _ _ _ _ _ eq_refl Pack) as [Final Array].
  cbn [heap setLocs setLoc] in Final, Array.
  assert (Range : pendCount (heap pinned) <= j < pendCount (heap folded)).
  { rewrite First, Zero, <- Final, <- End, Count. lia. }
  destruct (pushed _ _ _ _ _ _ _ Order Frame Small Bound j Range)
    as (i & g & v & Room & StoredAt & Push).
  assert (Here : Stored m j g (W (Z.of_nat i)) v).
  { unfold Stored. rewrite End, Array. exact StoredAt. }
  pose proof (match_push user levels ds (heap first) j i v g _ _ _ m count
    ClosedAt Rows (proj2 Room) Push Here Inside ltac:(lia) Pool) as Match.
  destruct (AguaLPendingLinked.preserved _ _ _ _ _ _ _ _ _ _ Small Match)
    as (fuel & s & returns & mid & vk & c & x & ws &
      _ & _ & Issued & _ & _ & Decoded & _).
  rewrite Dec in Decoded. injection Decoded as Same. subst pc.
  destruct Issued as (ci & code & _ & _ & _ & _ & _ & _ & _ & Tag & _).
  destruct (nth_error (preparedDecls user) i) as [d|] eqn:At.
  - pose proof (proj1 (proj1 (proj2 Rows) i d) At) as RowAt.
    destruct (from_row _ _ _ _ _ _ _ _ RowAt Tag) as (raw & _ & Read).
    exists d,raw. exact (conj At Read).
  - apply nth_error_None in At. lia.
Qed.

Definition Remaining input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    exists later, exists R : mem -> CachedState.CState -> Prop,
      AguaLPendingReadbackGrowth.Extends levels base later (heap s) /\
      (bound (W 200) (words (heap s) (tier0 1)) = true ->
        R (iwResetMemory (heap s)) CachedState.empty) /\
      Inner R mode fe entry k v g (vg pc).

Theorem reduce input pins m count last :
  FrontendZero input pins [marker count] m ->
  Handoff input pins m count -> PendingRun m count last ->
  exists user levels base entries,
    Parsed input user /\ Prepared input user levels base m count /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fe, Remaining input m count last user levels base entries mode fe ->
      CachedPending.walk mode fe entries = inr tt.
Proof.
  intros Front Hand Run.
  destruct (prepared _ _ _ _ Front) as (user & levels & base & Ready).
  assert (Parse : Parsed input user).
  { destruct Ready as (names & lists & graph & ds & k & sig & first & final & ParsedAt & _).
    exact ParsedAt. }
  destruct (AguaLPendingLinked.handoff _ _ _ _ (from_prepared _ _ _ _ Front) Hand)
    as (_ & Link & [_ Decode _] & _).
  pose proof (AguaLPendingSyntax.syntax _ _ _ _ Link) as Syntax.
  destruct (AguaLPendingRichQueue.translate _ _ _ _ Syntax)
    as (parsed & [Success _] & entries & Align & _).
  rewrite (proj1 Parse) in Success. injection Success as Id. subst parsed.
  exists user,levels,base,entries. split; [exact Parse|]. split; [exact Ready|].
  split; [exact Align|]. intros mode fe Rest.
  apply (AguaLPendingVisits.walk input m count (queueOf m (Z.to_nat (U count)))
    last user entries mode fe Syntax Run Align).
  intros j pc entry v g k s t Inside Here There Position Event.
  pose proof (Decode j Inside) as Dec. rewrite (nth_error_nth _ _ defaultPending Here) in Dec.
  rewrite queue_length in Inside.
  pose proof (source _ _ _ _ _ _ _ _ _ Hand Ready Inside Dec) as Read.
  destruct (Rest _ _ _ _ _ _ _ _ Inside Here There Position Ready Read Event)
    as (later & R & Growth & Cache & Core).
  refine (services R mode fe entry pc k v g (heap s) _ Core).
  intro Room. exact (start _ _ _ _ _ _ _ _ Read Position Growth (Cache Room)).
Qed.

End AguaLPendingReady.
Print Assumptions AguaLPendingReady.start.
Print Assumptions AguaLPendingReady.source.
Print Assumptions AguaLPendingReady.reduce.
