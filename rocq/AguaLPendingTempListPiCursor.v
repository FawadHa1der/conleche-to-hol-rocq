(** The eight possible callers. A fresh, nonempty scratch record cannot
    come from the reserved empty list or the flag-zero promotion site.
    Every other caller supplies exactly the end it just published. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaWriteRecordValue AguaLPendingLqPath AguaLPendingPinScope AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceWrites AguaLPendingTempListAfterNode
  AguaLPendingTempListAfterPublish AguaLPendingTempListAfterPublishNode
  AguaLPendingTempListAfterPublishRom AguaLPendingTempListAfterPiPaths
  AguaLPendingTempListAfterPiCopy AguaLPendingTempListPiScratch
  AguaLPendingTempListPiHot AguaLPendingTempListPiLast AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaWriteRecordValue AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiCursor.
Local Notation P := AguaCheckerSourceProgram.
Local Notation hot := AguaLPendingTempListPiHot.hot.
Local Notation node := AguaLPendingTempListAfterNode.node.
Lemma cases owner : allowed owner "intern_ls" = true ->
  hot owner \/ node owner \/ owner = "rom_levels" \/ owner = "pi_ls" \/ owner = "intern_reserved_pins".
Proof.
  intro Allowed. unfold allowed in Allowed. apply existsb_exists in Allowed.
  destruct Allowed as (name & InNames & Match). apply String.eqb_eq in Match. subst owner.
  change (In name ["intern_ls_iw";"intern_reserved_pins";"node_const";"pi_ls";
    "pre_node_const";"rom_levels";"spn_ls";"str_ls1"]) in InNames.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]]]; subst name;
    unfold AguaLPendingTempListPiHot.hot,AguaLPendingTempListAfterNode.node;auto 8.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke set64 ld64 add.
Section Actual.
Variables input pins : list X64Words.byte.
Theorem cursor owner k outputs args s vs t i o n :
    allowed owner "intern_ls" = true ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (vs,t) ->
    Inserted k (heap s) i o n -> poolTier (poolTop (heap s)) = W 1 ->
    n <> W 0 -> U o + U n = U (poolTop (heap s)).
Proof.
  intros Allowed Path Args Run New High Nonempty.
  destruct New as (_ & _ & (v & Flag & On) & _).
  pose proof (AguaLPendingSliceWrites.small input pins _ _ _ _ Path) as Small.
  pose proof (AguaLPendingTempListPiLast.strict _ _ _ _ _ _ Small Nonempty Run) as Bound.
  destruct (cases _ Allowed) as [Hot|[Node|[Rom|[Pi|Reserved]]]].
  - rewrite (AguaLPendingTempListPiHot.cursor input pins _ _ _ _ _ _ _ Hot Path Args Nonempty).
    symmetry. exact (pool_slice_add_unsigned _ _ Bound).
  - rewrite (AguaLPendingTempListAfterPublishNode.cursor input pins abiFuelM _ _ _ _ _ _ _
      Node Path Args Nonempty).
    symmetry. exact (pool_slice_add_unsigned _ _ Bound).
  - subst owner. apply (AguaLPendingTempListAfterPublishRom.cursor input pins abiFuelM
      _ _ _ _ _ _ Path Args). split;[exact Small|].
    pose proof (@ld64_bound _ _ _ _ Flag) as Room. rewrite one_unsigned in Room. lia.
  - subst owner. destruct (AguaLPendingTempListAfterPiPaths.source input pins _ _ _ _ _ _ Path Args)
      as (start & values & out & base & initial & replies & after & _ & _ & _ & _ & _ & Memory).
    exfalso. apply On. rewrite <-(front_id_ld64 _ _ _ _ Flag),Memory. apply read_word_here.
    apply Z.ltb_lt. pose proof (@ld64_bound _ _ _ _ Flag) as Room.
    rewrite Memory,size_set64 in Room. exact Room.
  - pose proof (AguaLPendingTempListAfterPublish.empty _ _ _ _ _ _ Path Reserved eq_refl) as Es.
    subst args. cbn [evalArgs evalE bind] in Args. injection Args as Offset Len.
    subst n. exfalso. apply Nonempty. reflexivity.
Qed.
Theorem fresh : Fresh input pins Geometry.
Proof.
  intros owner k outputs args s vs t i o n Allowed Path Args Run New High Nonempty.
  pose proof (cursor _ _ _ _ _ _ _ _ _ _ Allowed Path Args Run New High Nonempty) as Eq.
  pose proof (AguaLPendingTempListPiLast.strict _ _ _ _ _ _
    (AguaLPendingSliceWrites.small input pins _ _ _ _ Path) Nonempty Run) as Bound.
  assert (End : poolTop (heap s) = add o n).
  { apply U_injective. rewrite (pool_slice_add_unsigned _ _ Bound). symmetry. exact Eq. }
  rewrite End,(pool_slice_tier _ _ Bound) in High.
  split;[exact (proj1 (AguaLPendingTempListAfterPiCopy.geometry _ _ High Bound))|lia].
Qed.
End Actual.
End AguaLPendingTempListPiCursor.
Print Assumptions AguaLPendingTempListPiCursor.cursor AguaLPendingTempListPiCursor.fresh.
