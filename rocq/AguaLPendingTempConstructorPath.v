(** Preserve the physical successor and imax stores over every ordinary
    worker prefix. The result bounds come from the actual interner calls.
    Adapted from AguaLPendingTempParamPath and the level interner proofs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingTempPrefix AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingPinPushes AguaLArenaExtraConstructorFrame AguaLArenaHandle
  AguaLPendingTempSuccBounds AguaLPendingTempIMaxBounds AguaLPendingTempSortMemo
  AguaLPendingLevelSucc AguaLPendingLevelIMax AguaLArenaLevelInternInvoke AguaLArenaPairLevelInternInvoke
  AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaPairColumnCode
  AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingPinPushes AguaLArenaExtraConstructorFrame AguaLArenaReadFrameStores
  AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaPairColumnCode
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLArenaHandle AguaLArenaNameLevelInvariant.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempConstructorPath.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module S0 := AguaLPendingTempSuccBounds.
Module B := AguaLPendingTempIMaxBounds.
Module M := AguaLPendingTempSortMemo.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Definition Live m := S0.Store m /\ B.Store m.
Lemma initial_store graph m : Observed graph m -> Live m.
Proof.
  intros [Seen _].
  destruct (invariant_levels _ _ _ Seen) as [_ [Succ [_ [IMax _]]]].
  split; do 3 eexists; [exact Succ|exact IMax].
Qed.

Lemma frame_succ m t :
  StoreReadFrame (constructorSchema CSucc) m t ->
  (forall u, words t (tierA 55 u) = words m (tierA 55 u)) ->
  S0.Store m -> S0.Store t.
Proof.
  intros Frame Col (on & p & q & Before). exists on,p,q.
  exact (read_framed_word_column _ _ _ _ _ _ _ _ _ _ _ _ Frame Col Before).
Qed.
Lemma other_succ c m t :
  Footprint c m t -> c <> CSucc -> S0.Store m -> S0.Store t.
Proof.
  intros Frame Diff Before.
  refine (frame_succ _ _ (F.other _ _ _ _ Frame Diff) _ Before).
  intro u. apply (extra_arrays _ _ _ _ Frame).
  - destruct c; try discriminate; contradiction.
  - destruct c; discriminate.
  - destruct c; discriminate.
  - intro Eq. apply (f_equal arr) in Eq. discriminate.
Qed.
Lemma insert_succ k x s replies t :
  invoke P (exec P k) "intern_succ" [x] s = Ok (replies,t) ->
  S0.Store (heap s) -> S0.Store (heap t).
Proof.
  intros Run (on & p & q & Before).
  destruct (AguaLArenaLevelInternInvoke.level_intern_invoke LevelKind
    (constructorSchema CSucc) 55 arenaTagTable P k
    "intern_succ" "succ_find" "succ_push" (W 67108864) (W 2214592512)
    s x replies t on p q (levelHasParam arenaTagTable (heap s) x)
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    Before eq_refl AguaLPendingLevelSucc.find_code AguaLPendingLevelSucc.push_code
    AguaLPendingLevelSucc.intern_code Run) as (value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists on,p,q. exact Before.
  - rewrite Same. exists on,p,q. exact Before.
  - do 3 eexists. exact New.
  - do 3 eexists. exact New.
Qed.


Lemma frame_imax m t :
  StoreReadFrame (constructorSchema CIMax) m t ->
  (forall u, words t (tierA 57 u) = words m (tierA 57 u)) ->
  B.Store m -> B.Store t.
Proof.
  intros Frame Col (on & p & q & Before). exists on,p,q.
  exact (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ Frame Col Before).
Qed.
Lemma other_imax c m t :
  Footprint c m t -> c <> CIMax -> B.Store m -> B.Store t.
Proof.
  intros Frame Diff Before.
  refine (frame_imax _ _ (F.other _ _ _ _ Frame Diff) _ Before).
  intro u. apply (extra_arrays _ _ _ _ Frame).
  - destruct c; try discriminate; contradiction.
  - destruct c; discriminate.
  - destruct c; discriminate.
  - intro Eq. apply (f_equal arr) in Eq. discriminate.
Qed.
Lemma insert_imax k x y s replies t :
  invoke P (exec P k) "intern_imax" [x;y] s = Ok (replies,t) ->
  B.Store (heap s) -> B.Store (heap t).
Proof.
  intros Run (on & p & q & Before).
  destruct (AguaLArenaPairLevelInternInvoke.pair_level_intern_invoke LevelKind
    (constructorSchema CIMax) 57 arenaTagTable P k
    "intern_imax" "imax_find" "imax_push" (W 201326592) (W 2348810240)
    s x y replies t on p q (pairHasParam arenaTagTable (heap s) x y)
    (constructor_schema_wf CIMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    Before eq_refl AguaLPendingLevelIMax.find_code AguaLPendingLevelIMax.push_code
    AguaLPendingLevelIMax.intern_code Run) as (_ & _ & value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists on,p,q. exact Before.
  - rewrite Same. exists on,p,q. exact Before.
  - do 3 eexists. exact New.
  - do 3 eexists. exact New.
Qed.

Lemma restore m t : Reads m t -> Live m -> Live t.
Proof.
  intros [Frames [_ [ColS [_ ColI]]]] [Succ IMax].
  exact (conj (frame_succ _ _ (Frames CSucc) ColS Succ)
              (frame_imax _ _ (Frames CIMax) ColI IMax)).
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Run [Succ IMax].
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    pose proof (I.frame _ _ _ _ _ _ Good Run) as Frame. split.
    + destruct (F.cases c CSucc) as [Same|Different].
      * subst c. pose proof (I.size CSucc _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
        destruct values as [|x [|next tail]];try discriminate Size.
        exact (insert_succ _ _ _ _ _ Run Succ).
      * exact (other_succ _ _ _ Frame Different Succ).
    + destruct (F.cases c CIMax) as [Same|Different].
      * subst c. pose proof (I.size CIMax _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
        destruct values as [|x [|y [|next tail]]];try discriminate Size.
        exact (insert_imax _ _ _ _ _ _ Run IMax).
      * exact (other_imax _ _ _ Frame Different IMax).
  - destruct (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run) as [Frames [ColS [_ ColI]]].
    exact (conj (frame_succ _ _ (Frames CSucc eq_refl) ColS Succ)
                (frame_imax _ _ (Frames CIMax eq_refl) ColI IMax)).
Qed.

Theorem path owner n c s :
  ordinary root = true -> Live initial -> site owner n c s ->
  (hidden owner = true /\ silent c = true) \/ (safe c = true /\ Live (heap s)).
Proof.
  exact (AguaLPendingTempPrefix.path root fuel actual initial Live restore live_leaf owner n c s).
Qed.

Theorem constructors :
  ordinary root = true -> Live initial -> M.Constructors root fuel actual initial.
Proof.
  intros Active Start owner k x f es s args vs t Kind Case Path Eval Call.
  destruct (path _ _ _ _ Active Start Path) as [[Below _]|[_ [Succ IMax]]].
  - destruct Kind as [[_ [Who|[Who|Who]]]|[[_ [Who|Who]]|[_ Who]]];
      subst owner; discriminate Below.
  - destruct Case as [Eq|Eq]; subst f.
    + pose proof (I.size CSucc _ _ _ _ _ _ _ _ _ _ Path Eval) as Size.
      destruct args as [|a [|next tail]];try discriminate Size.
      exact (S0.low _ _ _ _ _ Succ Call).
    + pose proof (I.size CIMax _ _ _ _ _ _ _ _ _ _ Path Eval) as Size.
      destruct args as [|a [|b [|next tail]]];try discriminate Size.
      exact (B.low _ _ _ _ _ _ IMax Call).
Qed.
Theorem final vs t :
  ordinary root = true -> run P fuel root actual initial = Ok (vs,t) ->
  Live initial -> Live t.
Proof.
  exact (AguaLPendingTempPrefix.final root fuel actual initial Live restore live_leaf vs t).
Qed.
End Route.
End AguaLPendingTempConstructorPath.
Print Assumptions AguaLPendingTempConstructorPath.constructors.
Print Assumptions AguaLPendingTempConstructorPath.final.
