(** A worker can only start at its actual reset. Each subsequent state
    pair must have a history of matching successful infer, whnf or guard
    calls within this worker's visibility and fuel. The history admits
    additional orderings. Q allows arbitrary refinements
    such as finite memo validity or facts about the environment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare BlockInstall SourceIndex CachedState CachedLevels
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLHoistFrame AguaLAllocationFrame AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaCheckerSourceProgram AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingGuardIntegration AguaLPendingLqReset AguaLPendingLqEntry AguaLPendingLqTheorem
  AguaLPendingGuardOrigin.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqDomain.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


Local Notation P := AguaCheckerSourceProgram.

Inductive History (r : CachedCoreCalls.CoreFnsI) (k : nat) (v g body : word)
    (initial : mem) : mem -> CachedState.CState -> Prop :=
| Fresh : History r k v g body initial initial CachedState.empty
| Infer n m s w e replies next ty t :
    History r k v g body initial m s ->
    k = Datatypes.S n -> PhysicalExpr m w e ->
    run P n "infer" [W 0;v;W 0;w] m = Ok (replies,next) ->
    CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) ->
    PhysicalExpr next (head_word replies) ty ->
    History r k v g body initial next t
| Whnf n m s w e replies next ty t :
    History r k v g body initial m s ->
    k = Datatypes.S (Datatypes.S n) -> PhysicalExpr m w e ->
    run P n "whnf" [W 0;v;W 0;w] m = Ok (replies,next) ->
    CachedCoreCalls.whnf r 0 e s = BlockInstallation.ret (ty,t) ->
    PhysicalExpr next (head_word replies) ty ->
    History r k v g body initial next t
| Guard m s x u next :
    History r k v g body initial m s ->
    PhysicalLevel m x u -> Guards k v g body x m next ->
    UniverseCompare.isEquiv u Syntax.LZero = Some true ->
    History r k v g body initial next s.

Definition Refine (Q : mem -> CachedState.CState -> Prop)
    mode fe entry k v g group levels base initial m s :=
  AguaLPendingLqEntry.Relation levels base m s /\ Q m s /\
  History (CachedExecutable.core mode (view fe entry)) k v g (value_word group) initial m s.

Definition Checks Q mode fe entry k v g group levels base initial :=
  let R := Refine Q mode fe entry k v g group levels base initial in
  forall m s x u next,
    Inv (Tracked R g group) PhysicalExpr entry group m s ->
    PhysicalLevel m x u -> Guards k v g (value_word group) x m next ->
    forall n compared off len loaded bounded checkedHeap validated later,
      k = Datatypes.S (Datatypes.S n) ->
      AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
      HoistFrame m compared -> AllocationFrame compared loaded ->
      Chain group v n off len loaded bounded checkedHeap validated next ->
      Start entry group later loaded off len ->
      Start entry group later bounded off len ->
      Start entry group later checkedHeap off len ->
      Start entry group later validated off len ->
      Start entry group later next off len -> Frame loaded next ->
      UniverseCompare.isEquiv u Syntax.LZero = Some true ->
      Predicates fe entry /\ Q next s.

Theorem theorem_case Q mode fe entry k v g group levels base initial :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Checks Q mode fe entry k v g group levels base initial ->
  TheoremCase (Refine Q mode fe entry k v g group levels base initial)
    fe entry group k v g levels base.
Proof.
  intros Pin Rules m s x u next Before Read Calls.
  destruct (proj1 (proj1 Before)) as (Input & _ & HistoryAt).
  pose proof Input as StartAt.
  destruct StartAt as (_ & current & names & (Growth & State & Same & Entries) & _).
  split; [exists current; exact Growth|].
  intros n compared off len loaded bounded checkedHeap validated later
    Fuel Trace Compare Alloc Run Initial Bound Free Params EndState F.
  destruct (AguaLPendingLqTheorem.preserved _ _ _ _ _ _ _ _ _ _ Input
    Pin Read Trace Compare Alloc F) as [Yes Final].
  split.
  - exact (AguaLPendingGuardOrigin.cache names current m k x u compared State Read
      (AguaLPendingGuardOrigin.pin_retained _ _ _ _ Growth Pin Same) Entries).
  - destruct (Rules m s x u next Before Read Calls n compared off len loaded bounded
      checkedHeap validated later Fuel Trace Compare Alloc Run Initial Bound Free Params
      EndState F Yes) as [Passed QAfter].
    exact (conj Passed (conj Final (conj QAfter
      (Guard _ _ _ _ _ _ _ _ _ _ _ HistoryAt Read Calls Yes)))).
Qed.
End AguaLPendingLqDomain.
Print Assumptions AguaLPendingLqDomain.theorem_case.
