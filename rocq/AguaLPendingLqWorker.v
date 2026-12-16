(** Reduce the theorem guard to the four Boolean checks on a worker
    whose prepared zero pin, initial cache and live EREC are derived. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedLevels
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLHoistFrame AguaLAllocationFrame AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaCheckerSourceProgram AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingGuardIntegration AguaLPendingLqReset AguaLPendingLqEntry AguaLPendingLqTheorem.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqWorker.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.

Definition Calls mode fe entry k v g group levels base :=
  let R := AguaLPendingLqEntry.Relation levels base in
  let r := CachedExecutable.core mode (view fe entry) in
  let Rel := Inv (Tracked R g group) PhysicalExpr entry group in
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "infer" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) /\
       Inv R PhysicalExpr entry group next t /\ PhysicalExpr next (head_word replies) ty) /\
  (forall n m s w e replies next,
     k = Datatypes.S (Datatypes.S n) -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.whnf r 0 e s = BlockInstallation.ret (ty,t) /\
       Inv R PhysicalExpr entry group next t /\ PhysicalExpr next (head_word replies) ty) /\
  (vgKind group = Thm -> AguaLPendingLqTheorem.BooleanChecks fe entry group k v g levels base) /\
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word group] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)).

Definition Obligations input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    exists later, Extends levels base later (heap s) /\
      AguaLPendingLqReset.Cold (iwResetMemory (heap s)) /\
      Calls mode fe entry k v g (vg pc) levels base.

Lemma simulations mode fe entry k v g group levels base :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Calls mode fe entry k v g group levels base ->
  Simulations (AguaLPendingLqEntry.Relation levels base) mode fe entry k v g group levels base.
Proof.
  intros Pin (Infer & Whnf & Checks & Defeq).
  split; [exact Infer|]. split; [exact Whnf|]. split; [|exact Defeq].
  intro TheoremGroup. exact (AguaLPendingLqTheorem.theorem_case _ _ _ _ _ _ _ _
    Pin (Checks TheoremGroup)).
Qed.

Lemma initialized input user levels base m count last j pc v g k s t later :
  Prepared input user levels base m count ->
  Visit m count last j pc v g k s t ->
  Extends levels base later (heap s) ->
  AguaLPendingLqReset.Cold (iwResetMemory (heap s)) ->
  AguaLPendingLqEntry.Relation levels base (iwResetMemory (heap s)) CachedState.empty.
Proof.
  intros Ready Event Growth Cold.
  pose proof (AguaLPendingLqEntry.reset_growth _ _ _ _ Growth) as Step.
  destruct (observed _ _ _ _ Step) as (names & lists & graph & State & _).
  pose proof (AguaLPendingLqEntry.pin_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Event) as Pin.
  split; [exact CachedLevels.empty_valid|]. exists later,names.
  split; [|exact (AguaLPendingLqEntry.cold_valid _ _ _ _ Cold)].
  exact (conj Step (conj State (conj Pin (AguaLPendingLqEntry.cold_entries _ _ _ _ Cold)))).
Qed.

Theorem remaining input m count last user levels base entries mode fe :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Obligations input m count last user levels base entries mode fe ->
  AguaLPendingReady.Remaining input m count last user levels base entries mode fe.
Proof.
  intros Pin Facts. apply AguaLPendingGuardIntegration.remaining.
  intros j pc entry v g k s t Inside Here There Position Ready Rows Event.
  destruct (Facts _ _ _ _ _ _ _ _ Inside Here There Position Ready Rows Event)
    as (later & Growth & Cold & Rules).
  exists later,(AguaLPendingLqEntry.Relation levels base).
  split; [exact Growth|]. split.
  - intros _. exact (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Event Growth Cold).
  - exact (simulations _ _ _ _ _ _ _ _ _ Pin Rules).
Qed.

End AguaLPendingLqWorker.
Print Assumptions AguaLPendingLqWorker.simulations AguaLPendingLqWorker.initialized
  AguaLPendingLqWorker.remaining.
