(** Retain the live EREC decode in the worker relation. The actual
    reset, both infer calls, whnf and all successful theorem guards
    preserve this decode, so no simulation needs to recover it. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLHoistFrame AguaLAllocationFrame AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardIntegration.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.

Definition Live g group m :=
  decVG (erecP m) (Z.to_nat (U g)) = Some group.
Definition Tracked (R : mem -> CachedState.CState -> Prop) g group m s :=
  R m s /\ Live g group m.

Lemma initial m count last j pc v g k s t :
  Visit m count last j pc v g k s t -> Live g (vg pc) (iwResetMemory (heap s)).
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Decode & _ & Steps & _).
  destruct Steps as (resetWords & ready & ty & mid & sorted & after & flag & guarded &
    Reset & _).
  destruct (AguaLPendingCoreCalls.reset _ _ _ _ Reset) as [_ [Same _]].
  unfold Live. rewrite <- Same, (pool_run k "iw_reset" _ _ _ _ eq_refl Reset). exact Decode.
Qed.

Lemma guard_live k v g group x m next :
  Live g group m -> Guards k v g (value_word group) x m next -> Live g group next.
Proof.
  intros Decode (pins & ready & reply & compared & checkedWords & Pin & Equal & Two & Call).
  unfold Live.
  rewrite (pool_run k "install_value_guards" _ _ _ _ eq_refl Call),
    (pool_run k "lvl_eq_c" _ _ _ _ eq_refl Equal),
    (pool_run k "pin_word" _ _ _ _ eq_refl Pin).
  exact Decode.
Qed.

Lemma keep R entry g group m s :
  Live g group m -> Inv R PhysicalExpr entry group m s ->
  Inv (Tracked R g group) PhysicalExpr entry group m s.
Proof. intros Read [State Words]. exact (conj (conj State Read) Words). Qed.

Definition TheoremCase R fe entry group k v g levels base :=
  forall m s x u next,
    Inv (Tracked R g group) PhysicalExpr entry group m s -> PhysicalLevel m x u ->
    Guards k v g (value_word group) x m next ->
    (exists later, Extends levels base later m) /\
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
      Cache k m x u compared /\ Predicates fe entry /\ R next s.

Lemma required R fe entry group k v g levels base :
  TheoremCase R fe entry group k v g levels base ->
  Required (Tracked R g group) fe entry group k v g levels base.
Proof.
  intro Sim. apply AguaLPendingGuardGraphs.required.
  intros m s x u next Before Level Calls.
  pose proof (proj2 (proj1 Before)) as Decode.
  destruct (Sim _ _ _ _ _ Before Level Calls) as [Growth Run].
  split; [exact Decode|]. split; [exact Growth|].
  intros n compared off len loaded bounded checkedHeap validated later
    Fuel Trace Compare Alloc Subcalls Initial Bound Free Params EndState F.
  destruct (Run _ _ _ _ _ _ _ _ _ Fuel Trace Compare Alloc Subcalls Initial
    Bound Free Params EndState F) as (Memo & All & CacheAt).
  exact (conj Memo (conj All (conj CacheAt (guard_live _ _ _ _ _ _ _ Decode Calls)))).
Qed.

Definition Simulations R mode fe entry k v g group levels base :=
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
  (vgKind group = Thm -> TheoremCase R fe entry group k v g levels base) /\
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word group] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)).

Theorem inner R mode fe entry k v g levels base ds pc :
  RowsAt levels base ds pc -> at_position ds pc entry ->
  Simulations R mode fe entry k v g (vg pc) levels base ->
  Inner (Tracked R g (vg pc)) mode fe entry k v g (vg pc).
Proof.
  unfold Simulations. cbv beta zeta.
  intros Rows Position (Infer & Whnf & Case & Equal).
  apply (AguaLPendingGuardReachable.inner (Tracked R g (vg pc)) mode fe entry k v g
    levels base ds pc Rows Position).
  - intros n m s w e replies next Fuel Before Input Run.
    destruct (Infer _ _ _ _ _ _ _ Fuel Before Input Run) as (ty & t & Pure & After & Output).
    exists ty,t. split; [exact Pure|]. split; [|exact Output].
    apply keep; [|exact After]. unfold Live.
    rewrite (pool_run n "infer" _ _ _ _ eq_refl Run). exact (proj2 (proj1 Before)).
  - intros n m s w e replies next Fuel Before Input Run.
    destruct (Whnf _ _ _ _ _ _ _ Fuel Before Input Run) as (ty & t & Pure & After & Output).
    exists ty,t. split; [exact Pure|]. split; [|exact Output].
    apply keep; [|exact After]. unfold Live.
    rewrite (pool_run n "whnf" _ _ _ _ eq_refl Run). exact (proj2 (proj1 Before)).
  - intro Kind. apply required. exact (Case Kind).
  - exact Equal.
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
      Extends levels base later (heap s) /\
      (bound (W 200) (words (heap s) (tier0 1)) = true ->
        R (iwResetMemory (heap s)) CachedState.empty) /\
      Simulations R mode fe entry k v g (vg pc) levels base.

Theorem remaining input m count last user levels base entries mode fe :
  Remaining input m count last user levels base entries mode fe ->
  AguaLPendingReady.Remaining input m count last user levels base entries mode fe.
Proof.
  intros Rules j pc entry v g k s t Inside Here There Pos Start Rows Event.
  destruct (Rules _ _ _ _ _ _ _ _ Inside Here There Pos Start Rows Event)
    as (later & R & Growth & CacheAt & Run).
  exists later,(Tracked R g (vg pc)).
  split; [exact Growth|]. split.
  - intro Bound. exact (conj (CacheAt Bound) (initial _ _ _ _ _ _ _ _ _ _ Event)).
  - exact (inner R mode fe entry k v g levels base (preparedDecls user) pc Rows Pos Run).
Qed.
End AguaLPendingGuardIntegration.
Print Assumptions AguaLPendingGuardIntegration.initial.
Print Assumptions AguaLPendingGuardIntegration.guard_live.
Print Assumptions AguaLPendingGuardIntegration.inner.
Print Assumptions AguaLPendingGuardIntegration.remaining.
