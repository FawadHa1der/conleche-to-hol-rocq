(** Successful ordinary prefixes preserve the four graph observations.
    The only external obligations here are successful reached interners
    and pool operations. No assumption is made on a failed execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLEnvPromoteCv
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelPhysicalMetadata
  AguaLArenaNameLevelInvariant AguaLArenaNameMemoryReadback
  AguaLArenaUniverseListReadback AguaLArenaExprPhysicalReadback
  AguaLPendingReadbackGrowth AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode
  AguaCheckerSourceProgram AguaLPendingGuardLevels.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLEnvPromoteCv
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelPhysicalMetadata
  AguaLArenaNameLevelInvariant AguaLArenaNameMemoryReadback
  AguaLArenaUniverseListReadback AguaLArenaExprPhysicalReadback
  AguaLPendingReadbackGrowth AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerGraphFlow.
Local Notation P := AguaCheckerSourceProgram.

Definition Advance x t := exists y, Observed y t /\ Grows x y.
Lemma stay x m : Observed x m -> Advance x m.
Proof. intro Seen. exists x. exact (conj Seen (AguaLPendingGraphState.refl x)). Qed.
Lemma prior x y t : Grows x y -> Advance y t -> Advance x t.
Proof.
  intros Grow (z & Final & Next). exists z.
  exact (conj Final (AguaLPendingGraphState.trans _ _ _ Grow Next)).
Qed.

(** Both the node payload and the metadata of every successful view
    are fixed by the heap, including when the scratch tier is open. *)
Lemma same_levels m g h :
  LevelStores g m -> LevelStores h m -> LevelViewsExtend g h.
Proof.
  intros A B key n d View.
  assert (At : physicalLevelView m key = Some n).
  { rewrite (physical_level_view_stores _ _ _ A),View. reflexivity. }
  destruct (AguaLPendingGuardLevels.node _ _ _ _ B At) as (d' & View').
  pose proof (level_view_metadata _ _ _ _ _ (level_stores_observed _ _ A) View) as D.
  pose proof (level_view_metadata _ _ _ _ _ (level_stores_observed _ _ B) View') as D'.
  rewrite <- D,D'. exact View'.
Qed.

Lemma same m x y : Observed x m -> Observed y m -> Grows x y.
Proof.
  intros [A [Us E]] [B [Vs F]]. split.
  - intros h node View.
    rewrite <- (name_view_readback _ _ h (proj1 (invariant_names _ _ _ B))),
      (name_view_readback _ _ h (proj1 (invariant_names _ _ _ A))). exact View.
  - split.
    + exact (same_levels _ _ _ (invariant_levels _ _ _ A) (invariant_levels _ _ _ B)).
    + split.
      * intros h node View. rewrite <- (universe_list_view_readback _ _ h Vs),
          (universe_list_view_readback _ _ h Us). exact View.
      * intros h node View. rewrite <- (expr_view_readback _ _ h F),
          (expr_view_readback _ _ h E). exact View.
Qed.

Lemma align x y t : Advance x t -> Observed y t -> Grows x y.
Proof.
  intros (z & End & More) Seen.
  exact (AguaLPendingGraphState.trans _ _ _ More (same _ _ _ End Seen)).
Qed.
Lemma transport x m y t : Observed x m -> Observed y t -> Grows x y ->
  Extends (lg x) m (lg y) t.
Proof.
  intros [N [Us E]] [M [Vs F]] Grow.
  exists (ng x),(ng y),(ul x),(ul y),(eg x),(eg y).
  exact (conj N (conj M (conj Us (conj Vs (conj E (conj F Grow)))))).
Qed.

Local Opaque AguaCheckerSourceProgram U W set64.
Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Leaves :=
  forall owner k outputs f args s values replies t,
    leaf f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    forall y, Observed y (heap s) -> Advance y (heap t).

Hypothesis Support : Leaves.
Definition Sound n := forall c owner s r t,
  safe c = true -> site owner n c s ->
  exec P n c s = Ok (r,t) ->
  forall y, Observed y (heap s) -> Advance y (heap t).

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Safe Path Run y Seen;
    rewrite exec_unroll in Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (stay _ _ (AguaLPendingGraphState.read _ _ _ (plain _ _ _ _ _ v Safe Index) Seen)).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Advance y (heap mid)).
    { refine (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) _ y Seen).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + destruct After as (z & Middle & Grow).
      refine (prior _ _ _ Grow (IHd owner mid r t B
        (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) _ z Middle)).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + refine (IHc owner s r t A Chosen _ y Seen). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t B Chosen _ y Seen). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Advance y (heap mid)).
      { refine (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) _ y Seen).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * destruct After as (z & Middle & Grow).
        exact (prior _ _ _ Grow (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) Rest z Middle)).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact (stay _ _ Seen).
  - injection Run as Signal Last. subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Body y Seen).
    + exact (Support _ _ _ _ _ _ _ _ _ Stop Path Args Call y Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (stay _ _ (AguaLPendingGraphState.read _ _ _ (tier _ a u i e value j v Safe) Seen)).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ Run. discriminate Run.
Qed.

Lemma start replies t :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,t) ->
  exists fd r u, lookup P root = Some fd /\
    safe (body fd) = true /\
    exec P fuel (body fd) (State initial (localsInit actual)) = Ok (r,u) /\ heap u = t.
Proof.
  intros Allowed Run.
  pose proof (from_run _ _ _ _ _ _ Run) as Call. unfold invoke in Call.
  destruct (lookup P root) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[r last] [Body Done]].
  injection Done as Values SameHeap.
  exists fd,r,last. split; [first [exact Lookup|reflexivity]|].
  exact (conj (proj1 (closed _ checked _ _ Lookup) Allowed)
    (conj Body SameHeap)).
Qed.

Theorem growth x replies t :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,t) ->
  Observed x initial -> Advance x t.
Proof.
  intros Allowed Run Seen.
  destruct (start _ _ Allowed Run) as (fd & r & last & Lookup & Safe & Body & Back).
  rewrite <- Back.
  exact (sound _ _ _ _ _ _ Safe (@Begin _ _ _ _ _ Lookup) Body x Seen).
Qed.
End Route.
End AguaLPendingWorkerGraphFlow.
Print Assumptions AguaLPendingWorkerGraphFlow.same_levels AguaLPendingWorkerGraphFlow.same
  AguaLPendingWorkerGraphFlow.sound AguaLPendingWorkerGraphFlow.growth.
