(** Existing rows use the proved slice agreement for completed pool
    calls. Newly counted rows use the actual intern_ls arguments.
    Apply the ordinary-prefix induction without making any assumption
    about a successful continuation from a visited reader. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaUniverseListPhysical
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame AguaLPendingPinFootprint
  AguaLPendingWorkerPoolRows AguaLPendingWorkerPoolSlices AguaLPendingWorkerPushViews
  AguaLPendingTempListRead AguaLPendingTempListFresh AguaLPendingTempListPublish
  AguaLPendingTempPrefix AguaLPendingTempReplacementPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaUniverseListPhysical AguaLPendingGraphState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingTempListFresh.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListFlow.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Table := AguaLPendingTempListRead.Lists.
Local Opaque AguaCheckerSourceProgram W U run exec invoke.

Lemma framed m t : StoreReadFrame (constructorSchema CLevels) m t ->
  (forall u, words t (tierA 0 u) = words m (tierA 0 u)) ->
  Table m -> Table t.
Proof.
  intros Frame Pool Before u i Tier Open Live.
  rewrite (read_frame_open _ _ _ Frame) in Open.
  rewrite (read_frame_count _ _ _ Frame _ Tier) in Live.
  unfold universeListRecord. rewrite !(read_framed_field _ _ _ _ _ _ Frame).
  rewrite (words_same _ _ _ _ Pool). exact (Before u i Tier Open Live).
Qed.
Lemma restore m t : Reads m t -> Table m -> Table t.
Proof. intros [Frames [Pool _]]. exact (framed _ _ (Frames CLevels) Pool). Qed.
Lemma extend m t : readWord t (tier0 1) (W 1) = readWord m (tier0 1) (W 1) ->
  AguaLPendingWorkerPushViews.Lists m t -> Fresh m t -> Table m -> Table t.
Proof.
  intros Flag Keep Added Before u i Small Open Live.
  destruct (Z_lt_ge_dec (U i) (rows m u)) as [Old|New].
  - rewrite Flag in Open. rewrite (Keep _ _ Small Old). exact (Before _ _ Small Open Old).
  - apply (Added _ _ Small). split;[lia|exact Live].
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Slices : AguaLPendingWorkerPoolSlices.Live root fuel actual initial.
Hypothesis Width : AguaLPendingTempListPublish.Inputs root fuel actual initial.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Table (heap s) -> Table (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Intern|Pool].
  - destruct (AguaLPendingWorkerInternerFrame.cover _ Intern) as (c & Good & Equal). subst f.
    pose proof (AguaLPendingWorkerInternerFrame.frame _ _ _ _ _ _ Good Run) as Frame.
    pose proof (AguaLPendingPinFootprint.arrays _ _ _ Frame) as Arrays.
    destruct (AguaLPendingPinFootprint.cases c CLevels) as [Same|Different].
    + subst c.
      pose proof (proj1 (AguaLPendingWorkerPoolRows.call k "intern_ls" _ _ _ _
        (AguaLPendingWorkerPoolRows.sound k) eq_refl Run)) as Old.
      refine (extend _ _ (AguaLPendingPinFootprint.flag _ _ _ Frame) _
        (AguaLPendingTempListPublish.publish _ _ _ _ Width _ _ _ _ _ _ _ _ Path Args Run) Before).
      apply (AguaLPendingWorkerPoolSlices.lists _ _ Old).
      intros u i Tier Live. exact (words_same _ _ _ _ Arrays).
    + exact (framed _ _ (AguaLPendingPinFootprint.other _ _ _ _ Frame Different) Arrays Before).
  - pose proof (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Pool Run)
      CStr eq_refl) as Frame.
    pose proof (proj1 (AguaLPendingWorkerPoolRows.rows _ _ _ _ _ _ Pool Run)) as Old.
    destruct (Slices _ _ _ _ _ _ _ _ _ Pool Path Args Run) as [_ [Keep _]].
    exact (extend _ _ (read_frame_open _ _ _ Frame)
      (AguaLPendingWorkerPoolSlices.lists _ _ Old Keep)
      (AguaLPendingTempListPublish.pool _ _ _ _ Width _ _ _ _ _ _ _ _ _ Pool Path Args Run) Before).
Qed.
Theorem final replies t :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,t) ->
  Table initial -> Table t.
Proof.
  exact (AguaLPendingTempPrefix.final root fuel actual initial Table restore live_leaf replies t).
Qed.
Theorem reads : ordinary root = true -> Table initial ->
  AguaLPendingTempReplacementPath.Reads root fuel actual initial.
Proof.
  intros Root Init. split;[|split].
  all: intros k s Path; destruct (AguaLPendingTempPrefix.path root fuel actual initial Table restore live_leaf
      _ _ _ _ Root Init Path) as [[Below _]|[_ Before]];[discriminate Below|exact Before].
Qed.
End Root.
End AguaLPendingTempListFlow.
Print Assumptions AguaLPendingTempListFlow.reads.
Print Assumptions AguaLPendingTempListFlow.final.
