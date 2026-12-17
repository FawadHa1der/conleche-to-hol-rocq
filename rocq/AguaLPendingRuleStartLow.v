(** Persistent list widths also hold part-way through installation.
    Use the selected earlier heap itself as the endpoint of the
    descriptor provenance and payload arguments. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceRows AguaLPendingSliceClosed
  AguaLPendingSliceOwners AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites
  AguaLPendingTempListAfterTrace AguaLPendingTempListScratchResolved
  AguaLPendingTempListAfterPublished AguaLPendingTempListAfterPiJoin
  AguaLPendingTempListAfterDivision AguaLPendingTempListAfterParsed
  AguaLPendingTempListAfterReserved AguaLPendingTempListAfterRom
  AguaLPendingTempListAfterDirect AguaLPendingTempListAfterStoreCases
  AguaLPendingTempListAfterScratch AguaLPendingTempListAfterRemaining
  AguaLPendingRuleStartPath AguaLPendingTempListHandoff AguaLArenaUniverseListPhysical.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceRows AguaLPendingRuleStartPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartLow.
Local Notation P := AguaCheckerSourceProgram.

Local Notation isolated := AguaLPendingTempListAfterTrace.isolated.
Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma stores final : AguaLPendingTempListAfterWrites.Stores abiFuelM (loaded input pins) final.
Proof.
  apply (AguaLPendingTempListAfterStoreCases.stores abiFuelM (loaded input pins) final).
  apply (AguaLPendingTempListAfterDirect.stores input pins final).
  apply (AguaLPendingTempListAfterRom.stores input pins final).
  apply (AguaLPendingTempListAfterReserved.stores input pins final).
  apply (AguaLPendingTempListAfterParsed.stores input pins final).
  apply (AguaLPendingTempListAfterDivision.stores input pins final).
  apply (AguaLPendingTempListAfterPiJoin.stores input pins final).
  exact (AguaLPendingTempListAfterPublished.stores input pins final).
Qed.
Lemma inserts final : AguaLPendingTempListAfterTrace.Inserts abiFuelM (loaded input pins) final.
Proof.
  apply (AguaLPendingTempListAfterRemaining.inserts abiFuelM (loaded input pins) final).
  apply (AguaLPendingTempListAfterScratch.inserts abiFuelM (loaded input pins) final).
  apply (AguaLPendingTempListAfterRom.inserts input pins final).
  apply (AguaLPendingTempListAfterParsed.inserts input pins final).
  apply (AguaLPendingTempListAfterPiJoin.insertions input pins final).
  exact (AguaLPendingTempListScratchResolved.remaining input pins final).
Qed.
Definition Data final m :=
  Good (Source input pins) m /\ AguaLPendingTempListAfterCells.Valid final m.
Lemma accepted owner c : AguaLPendingTempListAfterWrites.accepted owner c = true ->
  AguaLPendingSliceTrace.safe owner c = true.
Proof.
  induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    cbn [AguaLPendingTempListAfterWrites.accepted AguaLPendingSliceTrace.safe];
    intro Test; try exact Test; try exact (IH Test);
    apply andb_true_iff in Test as [A B]; try exact A;
    apply andb_true_iff; exact (conj (IHa A) (IHb B)).
Qed.
Lemma extend final owner k c s t :
  At owner (Datatypes.S k) c s -> isolated owner = false ->
  Data final (heap s) -> step P (exec P k) c s = Ok (Normal,t) -> Data final (heap t).
Proof.
  intros Path Main [Origins Width] Run. rewrite <- exec_unroll in Run.
  pose proof (ordinary_site _ _ _ _ _ _ Path Main) as Checked.
  split.
  - exact (AguaLPendingSliceTrace.sound abiFuelM (loaded input pins)
      (Datatypes.S k) c owner s Normal t (accepted _ _ Checked) Path Origins Run).
  - exact (AguaLPendingTempListAfterTrace.sound abiFuelM (loaded input pins) final
      (stores _) (inserts _) (Datatypes.S k) c owner s Normal t Checked Path Width Run).
Qed.
Lemma reached final owner k c s :
  At owner k c s -> isolated owner = false -> Data final (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Main.
  - exact (conj (AguaLPendingSliceHandoff.empty input pins _)
      (AguaLPendingSliceHandoff.empty input pins _)).
  - exact (IH Main).
  - exact (extend _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Parent) Main (IH Main) PrefixRun).
  - exact (IH Main).
  - exact (IH Main).
  - exact (extend _ _ _ _ _ _ (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) Main (IH Main) PrefixRun).
  - exact (IH (parent _ _ _ _ _ _ _ _ Parent Main)).
Qed.
Theorem persistent owner k c s : At owner k c s -> isolated owner = false ->
  AguaLPendingTempListHandoff.Persistent (heap s).
Proof.
  intros Path Main i Live.
  destruct (reached (heap s) _ _ _ _ Path Main) as [Origins Width].
  set (o := field (constructorSchema CLevels) (heap s) (W 0) i (W 0)).
  set (n := field (constructorSchema CLevels) (heap s) (W 0) i (W 1)).
  assert (Row : Pick (heap s) Ls i o n) by exact (conj Live (conj eq_refl eq_refl)).
  pose proof (Origins _ _ _ _ Row) as New.
  pose proof (AguaLPendingSliceOwners.offsets input pins (heap s)
    (AguaLPendingSliceClosed.remaining input pins (heap s)) _ _ _ _ Row New) as Tag.
  pose proof (proj1 (exact_bound _ _ (masked _ _ _ _ _ _ New)) Tag) as Room.
  exact (proj1 (AguaLPendingTempListAfterCells.payload _ _ _ Room)
    (Width _ _ _ _ Row eq_refl Row Room)).
Qed.
End Loaded.
End AguaLPendingRuleStartLow.
