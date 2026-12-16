(** Reduce the pure cached worker result to four explicit simulation
    properties on the concrete call chain. The abstract relations are
    local to a single check, with a fixed visibility and restricted
    environment. No semantic simulation is postulated globally. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceCheckerSplit
  CachedState CachedCoreCalls CachedBinderInference CachedDeclarationChecks
  CachedIndexedValues CachedExecutable CachedPending
  X64Words AguaL AguaLEnvRec AguaLPreparedSourceRows AguaLPendingDecode
  AguaLPendingPhaseB AguaLPendingDecodedCalls AguaLPendingSyntax AguaLPendingReads
  AguaLPendingRichQueue AguaLPendingValueCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingPhaseB AguaLPendingDecodedCalls AguaLPendingSyntax
  AguaLPendingRichQueue AguaLPendingValueCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorker.

Local Opaque AguaCheckerSourceProgram invoke exec run U W add
  CachedExecutable.core CachedPending.check CachedIndexedValues.theoremGuards.

Definition view fe entry := SourceIndex.restrictTo fe (CachedPending.visibility entry).
Definition header entry := SourceCheckerSplit.header (CachedPending.group entry).
Definition body_expr entry := SourceCheckerSplit.value (CachedPending.group entry).

(** At each boundary the cache passed to the next source operation is
    exactly the cache returned by the preceding one. The pure theorem
    guard may change the staged heap and must still relate to that cache. *)
Lemma worker mode fe entry inferred level inferredBody s1 s2 s3 s4 :
  let r := CachedExecutable.core mode (view fe entry) in
  CachedCoreCalls.infer r 0 (cv_type (header entry)) CachedState.empty =
    BlockInstallation.ret (inferred,s1) ->
  CachedBinderInference.ensureSortI r 0 inferred s1 = BlockInstallation.ret (level,s2) ->
  (SourceCheckerSplit.kind (CachedPending.group entry) = SourceCheckerSplit.TheoremValue ->
     CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) level =
       BlockInstallation.ret tt) ->
  CachedCoreCalls.infer r 0 (body_expr entry) s2 = BlockInstallation.ret (inferredBody,s3) ->
  CachedCoreCalls.defeq r 0 inferredBody (cv_type (header entry)) s3 =
    BlockInstallation.ret (true,s4) ->
  CachedPending.fresh mode fe entry = inr tt.
Proof.
  intros r TypeRun SortRun Guard Value Equal.
  apply (proj2 (CachedPending.fresh_success mode fe entry)). exists s4.
  rewrite CachedPending.fresh_reference.
  change (CachedIndexedValues.group r (view fe entry) (CachedPending.group entry)
    CachedState.empty = BlockInstallation.ret (tt,s4)).
  unfold CachedIndexedValues.group, CachedDeclarationChecks.typeI, CachedDeclarationChecks.valueI.
  unfold header, body_expr in *.
  unfold CachedState.bindC. rewrite TypeRun. cbn [BlockInstallation.bind BlockInstallation.ret fst snd].
  rewrite SortRun. cbn [BlockInstallation.bind BlockInstallation.ret fst snd].
  assert (Passed :
    (match SourceCheckerSplit.kind (CachedPending.group entry) with
     | SourceCheckerSplit.TheoremValue =>
       CachedIndexedValues.theoremGuards (view fe entry)
         (SourceCheckerSplit.header (CachedPending.group entry))
         (SourceCheckerSplit.value (CachedPending.group entry)) level
     | _ => BlockInstallation.ret tt
     end) = BlockInstallation.ret tt).
  { destruct (SourceCheckerSplit.kind (CachedPending.group entry)) eqn:K;
      [reflexivity|apply Guard; first [exact K | reflexivity]|reflexivity]. }
  rewrite Passed. cbn [CachedDeclarationChecks.lift BlockInstallation.bind BlockInstallation.ret fst snd].
  rewrite Value. cbn [BlockInstallation.bind BlockInstallation.ret fst snd].
  rewrite Equal. reflexivity.
Qed.

Section OneCheck.
Variables (R : mem -> CachedState.CState -> Prop)
  (E : mem -> word -> Expr -> Prop) (L : mem -> word -> Level -> Prop).

Definition Inv entry group m s :=
  R m s /\ E m (type_word group) (cv_type (header entry)) /\
  E m (value_word group) (body_expr entry).

Definition Simulates mode fe entry k v g group :=
  let r := CachedExecutable.core mode (view fe entry) in
  (forall m s w e replies next,
     Inv entry group m s -> E m w e ->
     run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) /\
       Inv entry group next t /\ E next (head_word replies) ty) /\
  (forall m s w e replies next,
     Inv entry group m s -> E m w e ->
     run AguaCheckerSourceProgram k "ensure_sort_core" [v;W 0;w] m = Ok (replies,next) ->
     exists u t, CachedBinderInference.ensureSortI r 0 e s = BlockInstallation.ret (u,t) /\
       Inv entry group next t /\ L next (head_word replies) u) /\
  (forall m s w u next,
     vgKind group = Thm ->
     Inv entry group m s -> L m w u ->
     Guards k v g (value_word group) w m next ->
     CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) u =
       BlockInstallation.ret tt /\ Inv entry group next s) /\
  (forall m s w e replies next,
     Inv entry group m s -> E m w e ->
     run AguaCheckerSourceProgram k "is_def_eq_core" [v;W 0;w;type_word group] m =
       Ok (replies,next) ->
     head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)).

Lemma simulate mode fe entry k v g group m t :
  SourceCheckerSplit.kind (CachedPending.group entry) = rich_kind (vgKind group) ->
  (forall values ready,
    run AguaCheckerSourceProgram k "iw_reset" [] m = Ok (values,ready) ->
    Inv entry group ready CachedState.empty) ->
  Simulates mode fe entry k v g group -> Trace k v g group m t ->
  CachedPending.fresh mode fe entry = inr tt.
Proof.
  intros K Start Sim Steps. unfold Simulates in Sim. cbv beta zeta in Sim.
  destruct Sim as (Infer & SortRun & Guard & Equal).
  destruct Steps as (reset & ready & ty & middle & sorted & after & tag & guarded &
    Reset & TypeWord & ValueWord & TypeCall & SortCall & Tag & Kind & Branch &
    inferred & compared & replies & BodyCall & Compare & Nonzero).
  pose proof (Start reset ready Reset) as Initial.
  destruct (Infer _ _ _ _ _ _ Initial (proj1 (proj2 Initial)) TypeCall)
    as (expected & s1 & TypeRun & M1 & ExprAt).
  destruct (SortRun _ _ _ _ _ _ M1 ExprAt SortCall) as (u & s2 & Sorted & M2 & LevelAt).
  assert (Pass : (SourceCheckerSplit.kind (CachedPending.group entry) =
      SourceCheckerSplit.TheoremValue ->
      CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) u =
        BlockInstallation.ret tt) /\ Inv entry group guarded s2).
  { rewrite K. destruct (vgKind group) eqn:VK;
      try rewrite VK in Branch; cbn [theorem_kind] in Branch; cbn [rich_kind].
    - subst guarded. split; [discriminate|exact M2].
    - destruct (Guard _ _ _ _ _ eq_refl M2 LevelAt Branch) as [Good G].
      split; [intro; exact Good|exact G].
    - subst guarded. split; [discriminate|exact M2]. }
  destruct Pass as [TheoremGuard M].
  destruct (Infer _ _ _ _ _ _ M (proj2 (proj2 M)) BodyCall) as (actual & s3 & Body & M3 & Actual).
  destruct (Equal _ _ _ _ _ _ M3 Actual Compare Nonzero) as [s4 Eq].
  exact (worker mode fe entry expected u actual s1 s2 s3 s4 TypeRun Sorted TheoremGuard Body Eq).
Qed.
End OneCheck.

Definition Services mode fe entry pc v g k m :=
  exists (R : mem -> CachedState.CState -> Prop)
    (E : mem -> word -> Expr -> Prop) (L : mem -> word -> Level -> Prop),
    (forall values ready,
       run AguaCheckerSourceProgram k "iw_reset" [] m = Ok (values,ready) ->
       Inv R E entry (vg pc) ready CachedState.empty) /\
    Simulates R E L mode fe entry k v g (vg pc).

(** The remaining obligations are local to actual calls. Retain their
    precise queue indices, heap frames, and decoded EREC rows. *)
Theorem walk input m count queue last user records mode fe :
  QueueSyntax input m count queue -> PendingRun m count last ->
  aligned (preparedDecls user) queue records ->
  (forall j pc entry g i v k s t,
     j < List.length queue ->
     nth_error queue j = Some pc -> nth_error records j = Some entry ->
     at_position (preparedDecls user) pc entry ->
     nth_error (AguaLPendingReads.records m) (3*j) = Some g ->
     nth_error (AguaLPendingReads.records m) (3*j+1) = Some i ->
     nth_error (AguaLPendingReads.records m) (3*j+2) = Some v ->
     Z.to_nat (U i) = pos pc -> Z.to_nat (U v) = vis pc ->
     AguaLPendingReads.records (heap s) = AguaLPendingReads.records m ->
     erecP (heap s) = erecP m -> erecP (heap t) = erecP m ->
     decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc) ->
     invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
       "check_value_group" [v;g] s = Ok ([W 0],t) ->
     Trace k v g (vg pc) (heap s) (heap t) ->
     Services mode fe entry pc v g k (heap s)) ->
  CachedPending.walk mode fe records = inr tt.
Proof.
  intros Syntax Run Aligned LocalStep.
  apply (AguaLPendingRichQueue.walk input m count queue last user records mode fe Syntax Run Aligned).
  intros j pc entry Inside Here There Position Call.
  destruct (AguaLPendingValueCalls.recorded m j pc Call) as
    (g & i & v & k & s & t & G & I & V & Pos & Vis & Frame & Pool & EndPool & Decode & Check & Steps).
  destruct (LocalStep j pc entry g i v k s t Inside Here There Position
      G I V Pos Vis Frame Pool EndPool Decode Check Steps) as (R & E & L & Start & Ops).
  destruct Position as (d & grp & _ & _ & Kind & Entry).
  assert (Match : SourceCheckerSplit.kind (CachedPending.group entry) = rich_kind (vgKind (vg pc)))
    by (rewrite Entry; exact Kind).
  exact (simulate R E L mode fe entry k v g (vg pc) (heap s) (heap t) Match Start Ops Steps).
Qed.
End AguaLPendingWorker.
Print Assumptions AguaLPendingWorker.worker.
Print Assumptions AguaLPendingWorker.simulate.
Print Assumptions AguaLPendingWorker.walk.
