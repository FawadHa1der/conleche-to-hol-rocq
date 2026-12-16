(** Simultaneous graph and sort preservation. Successful prefixes
    supply facts to the next site, including the result of ensure_sort.
    Adapted from AguaLPendingWorkerLevelFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerLeafEffects
  AguaLPendingWorkerPoolFrame AguaLPendingWorkerInterns
  AguaLPendingWorkerLevelSites AguaLPendingPinFootprint AguaLPendingChildRead
  AguaLPendingChildScope AguaLPendingChildLevelSites AguaLPendingExprFlow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerInternerFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildFlow.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module R := AguaLPendingExprFlow.
Module E := AguaLPendingWorkerLeafEffects.
Module Iw := AguaLPendingWorkerInterns.
Local Opaque AguaCheckerSourceProgram U W set64.

Lemma reads m t : Reads m t -> C.Good m -> C.Post m t.
Proof.
  intros Frame [Sorts [y Before]].
  pose proof (AguaLPendingGraphState.read _ _ _ Frame Before) as After.
  split.
  - split;[exact (R.framed _ _ _ (proj1 Frame CSort) Before (stay _ _ After) Sorts)|].
    exists y. exact After.
  - intros x View. exact (stay _ _ (AguaLPendingGraphState.read _ _ _ Frame View)).
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Hypothesis Keys : R.Keys root fuel actual initial.
Hypothesis Fields : D.Arrays root fuel actual initial.
Hypothesis Allocate : E.Pools root fuel actual initial.

Lemma children owner k outputs c args s values replies t :
  (c = CSucc \/ c = CMax \/ c = CIMax) ->
  site owner (Datatypes.S k) (Call outputs (intern c) args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
  D.At owner (Datatypes.S k) (Call outputs (intern c) args) s ->
  forall x, In x values -> E.Present (heap s) x.
Proof.
  intros Kind Path Args Run Scope.
  refine (Scope _ values Args). destruct Kind as [Eq|[Eq|Eq]];subst c;reflexivity.
Qed.

Lemma effect owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  D.At owner (Datatypes.S k) (Call outputs f args) s ->
  forall y, Observed y (heap s) -> Advance y (heap t).
Proof.
  intros Select Path Args Call Scope.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (cover _ Main) as (c & Good & Equal). subst f.
    pose proof (AguaLPendingWorkerInternerFrame.size c _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
    refine (E.complete c k values s replies t Good Size Call _).
    destruct (AguaLPendingPinFootprint.cases c CZero) as [Same|Zero]; [subst c;exact I|].
    destruct (AguaLPendingPinFootprint.cases c CParam) as [Same|Param]; [subst c;exact I|].
    destruct (Iw.partition _ Good Zero Param) as [Family|Level].
    + exact (Iw.records _ _ _ _ _ _ Family Call).
    + exact (Iw.levels _ _ _ _ Level Size
        (children _ _ _ _ _ _ _ _ _ Level Path Args Call Scope)).
  - exact (AguaLPendingWorkerPoolFrame.preserved _ _ _ _ _ _ Other Call
      (Allocate _ _ _ _ _ _ _ _ _ Other Path Args Call)).
Qed.
Lemma leaf_post owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  D.At owner (Datatypes.S k) (Call outputs f args) s ->
  C.Good (heap s) -> C.Post (heap s) (heap t).
Proof.
  intros Select Path Args Call Scope [Sorts [y Seen]].
  pose proof (effect _ _ _ _ _ _ _ _ _ Select Path Args Call Scope) as More.
  split;[|exact More]. split.
  - exact (R.leaf_sorts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Keys Select Path Args Call Seen (More _ Seen) Sorts).
  - destruct (More _ Seen) as (z & After & _). exists z. exact After.
Qed.
Definition Sound n := forall c owner s r t,
  safe c = true -> site owner n c s -> D.At owner n c s ->
  exec P n c s = Ok (r,t) ->
  C.Good (heap s) -> C.Post (heap s) (heap t).

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Safe Path Scope Run Seen;
    rewrite exec_unroll in Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact (C.identity _ Seen).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact (C.identity _ Seen).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (reads _ _ (plain _ _ _ _ _ v Safe Index) Seen).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : C.Post (heap s) (heap mid)).
    { refine (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) _ Seen).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + pose proof (D.supply _ _ _ _ _ _ _ _ Fields (@First _ _ _ _ _ _ _ _ _ Path)) as Data.
      refine (C.chain _ _ _ After (IHd owner mid r t B
        (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) (proj2 Scope mid Prefix After Data) _ (proj1 After))).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    pose proof (Scope value Condition) as Inner. destruct value.
    + refine (IHc owner s r t A Chosen Inner _ Seen). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t B Chosen Inner _ Seen). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : C.Post (heap s) (heap mid)).
      { refine (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) (D.loop owner k b c s Scope Condition) _ Seen).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (C.chain _ _ _ After (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) (D.again owner k b c s mid Scope Condition Body) Rest (proj1 After))).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact (C.identity _ Seen).
  - injection Run as Signal Last. subst t. exact (C.identity _ Seen).
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact (C.identity _ Seen).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
        (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Seen) Body Seen).
    + exact (leaf_post _ _ _ _ _ _ _ _ _ Stop Path Args Call Scope Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (reads _ _ (tier _ a u i e value j v Safe) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ _ Run. discriminate Run.
Qed.

End Route.
End AguaLPendingChildFlow.
