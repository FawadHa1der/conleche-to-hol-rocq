(** All eight possible callers of intern_ls. The pi_ls call
    necessarily observes a cleared mode. Each other producer
    gives a vector of narrow words at the actual argument slice. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLAbiLayout
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontIdGet
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempHandles
  AguaLPendingTempListAfterPiPaths AguaLPendingTempListAfterProducers
  AguaLPendingTempListFresh AguaLPendingTempListPiScratch
  AguaLPendingTempListScratchIwList AguaLPendingTempListScratchOne
  AguaLPendingTempListScratchNode AguaLPendingTempListScratchRomPaths
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLAbiLayout
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontIdGet
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempHandles
  AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchFresh.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U exec invoke abiFuelM set64 ld64.
Lemma off m f : ld64 (set64 m (tier0 1) (W 1) (W 0)) (tier0 1) (W 1) = Ok f -> f = W 0.
Proof.
  intro Load. pose proof (@ld64_bound _ _ _ _ Load) as Size.
  rewrite size_set64 in Size. rewrite <- (front_id_ld64 _ _ _ _ Load).
  apply read_word_here. unfold bound. exact (proj2 (Z.ltb_lt _ _) Size).
Qed.
Theorem all input pins owner k outputs args s i o n :
  allowed owner "intern_ls" = true ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  Inserted k (heap s) i o n -> AguaLPendingTempListFresh.Payload (heap s) o n.
Proof.
  intros Members Path Args [_ [Room [[flag [Read Open]] _]]].
  change (existsb (String.eqb owner)
    ["intern_ls_iw";"intern_reserved_pins";"node_const";"pi_ls";"pre_node_const";
     "rom_levels";"spn_ls";"str_ls1"] = true) in Members.
  apply existsb_exists in Members as [f [Names Same]]. apply String.eqb_eq in Same.
  subst owner. cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - exact (AguaLPendingTempListScratchIwList.payload _ _ _ _ _ _ _ _ Path Args).
  - exact (AguaLPendingTempListAfterProducers.ready _ _ _ _ _ _ _ _ _
      (or_intror eq_refl) Path Args).
  - exact (AguaLPendingTempListScratchNode.payload _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl) Path Args Room).
  - destruct (AguaLPendingTempListAfterPiPaths.source input pins _ _ _ _ _ _ Path Args)
      as (start & vs & out & base & initial & replies & after & Produced).
    destruct Produced as (_ & _ & _ & _ & _ & Memory).
    rewrite Memory in Read. exfalso. exact (Open (off _ _ Read)).
  - exact (AguaLPendingTempListScratchNode.payload _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl) Path Args Room).
  - exact (AguaLPendingTempListScratchRomPaths.payload _ _ _ _ _ _ _ _ _ Path Args Room).
  - exact (AguaLPendingTempListAfterProducers.ready _ _ _ _ _ _ _ _ _
      (or_introl eq_refl) Path Args).
  - exact (AguaLPendingTempListScratchOne.payload _ _ _ _ _ _ _ _ Path Args).
Qed.
Theorem fresh input pins : Fresh input pins Payload.
Proof.
  intros owner k outputs args s vs t i o n Allowed Path Eval _ New _ _.
  pose proof (all input pins _ _ _ _ _ _ _ _ Allowed Path Eval New) as Width.
  unfold Payload. apply Forall_forall. intros h Member _.
  exact (proj1 (Forall_forall _ _) Width h Member).
Qed.
End AguaLPendingTempListScratchFresh.
Print Assumptions AguaLPendingTempListScratchFresh.all AguaLPendingTempListScratchFresh.fresh.
