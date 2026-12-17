(** Cover every checked caller of intern_ls. Scratch callers cannot
    produce a persistent insertion. The reserved descriptor is empty.
    Parsed and ROM descriptors end at the active low cursor, while
    promotion ends at the separately saved persistent cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSlots AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingPinScope AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceWrites AguaLPendingSliceClosed
  AguaLPendingSliceBypass AguaLPendingTempListAfterCells AguaLPendingTempListAfterRemaining
  AguaLPendingTempListAfterScratch AguaLPendingTempListAfterRom AguaLPendingTempListAfterNode
  AguaLPendingTempListAfterParsed AguaLPendingTempListAfterFrontierInsert
  AguaLPendingTempListAfterPublishNode AguaLPendingTempListAfterPublishRom
  AguaLPendingTempListAfterPublishPi AguaCheckerSourceProgram AguaCheckerSourcePart025.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSlots AguaLFrontIdGet
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceRows AguaLPendingSliceIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPublish.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Notation isolated := AguaLPendingSliceWrites.isolated.
Fixpoint zero c : Prop := match c with
  | Seq a b | Ite _ a b => zero a /\ zero b
  | While _ a => zero a
  | Call _ f args => f = "intern_ls" -> args = [Const (W 0);Const (W 0)]
  | _ => True
  end.
Lemma reserved : zero (body AguaCheckerSourceFn0830).
Proof.
  cbn [body AguaCheckerSourceFn0830 zero]. repeat split;intros;first [reflexivity|discriminate].
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke set64 add.
Lemma empty fuel initial owner k c s :
  site fuel initial owner k c s -> owner = "intern_reserved_pins" -> zero c.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (IH Which).
  - exact (IH Which).
  - subst f. rewrite AguaLPendingSliceBypass.reserve in Lookup.
    injection Lookup as Eq. subst fd. exact reserved.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma active owner k c s :
  At owner k c s -> isolated owner = false ->
  ld64 (heap s) (tier0 1) (W 1) = Ok (W 0) ->
  alloc0Q (heap s) = poolTop (heap s).
Proof.
  intros Path Open Flag.
  pose proof (proj1 (AguaLPendingSliceWrites.reached input pins
    (AguaLPendingSliceClosed.room _ _) _ _ _ _ Path Open)) as Cursor.
  unfold alloc0Q,alloc0Low. rewrite (Cursor (front_id_ld64 _ _ _ _ Flag)),X64Words.eqb_refl.
  reflexivity.
Qed.
Lemma node owner k outputs args s o n :
  AguaLPendingTempListAfterNode.node owner ->
  At owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  ld64 (heap s) (tier0 1) (W 1) = Ok (W 0) ->
  Inside o n -> n <> W 0 -> U o + U n = U (alloc0Q (heap s)).
Proof.
  intros Name Path Args Flag Room Live.
  assert (Open : isolated owner = false) by (destruct Name as [->| ->];reflexivity).
  rewrite (active _ _ _ _ Path Open Flag),
    (AguaLPendingTempListAfterPublishNode.cursor input pins abiFuelM _ _ _ _ _ _ _
      Name Path Args Live).
  rewrite add_unsigned,Z.mod_small;[reflexivity|].
  unfold AguaLPendingTempListAfterCells.Inside in Room. pose proof (U_range o). pose proof (U_range n).
  unfold wordModulus. lia.
Qed.
Lemma rom k outputs args s o n :
  At "rom_levels" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  ld64 (heap s) (tier0 1) (W 1) = Ok (W 0) ->
  U o + U n = U (alloc0Q (heap s)).
Proof.
  intros Path Args Flag.
  assert (Size : AguaLPendingPinScope.Storage (heap s)).
  { split;[exact (AguaLPendingSliceWrites.small input pins _ _ _ _ Path)|].
    pose proof (@ld64_bound _ _ _ _ Flag) as Room. rewrite one_unsigned in Room. lia. }
  rewrite (active _ _ _ _ Path eq_refl Flag).
  exact (AguaLPendingTempListAfterPublishRom.cursor input pins abiFuelM _ _ _ _ _ _ Path Args Size).
Qed.
Local Lemma include_eq (x y : Z) : x = y -> x <= y.
Proof. lia. Qed.
Theorem publications final : AguaLPendingTempListAfterFrontierInsert.Publishes input pins final.
Proof.
  intros owner k outputs args s replies t i o n Allowed Path Args Run New End Room Live.
  destruct (AguaLPendingTempListAfterRemaining.cases _ Allowed) as [[Span|Reserve]|Rest].
  - subst owner. exfalso. exact (AguaLPendingTempListAfterScratch.cannot_insert
      _ _ _ _ _ _ _ _ _ Path eq_refl New).
  - pose proof (empty _ _ _ _ _ _ Path Reserve eq_refl) as Es. subst args.
    cbn [evalArgs evalE bind] in Args. injection Args as Offset Len.
    subst n. exfalso. apply Live. reflexivity.
  - destruct (AguaLPendingTempListAfterScratch.cases _ Rest) as [Hot|Cold].
    + exfalso. exact (AguaLPendingTempListAfterScratch.cannot_insert _ _ _ _ _ _ _ _ _ Path Hot New).
    + destruct New as (_ & _ & Flag & _). apply include_eq.
      destruct (AguaLPendingTempListAfterRom.cases _ Cold) as [Source|Last].
      * subst owner. exact (rom _ _ _ _ _ _ Path Args Flag).
      * destruct (AguaLPendingTempListAfterParsed.producers _ Last) as [Parser|Pi].
        -- exact (node _ _ _ _ _ _ _ Parser Path Args Flag Room Live).
        -- subst owner. exact (AguaLPendingTempListAfterPublishPi.cursor input pins _ _ _ _ _ _ Path Args).
Qed.
End Actual.
End AguaLPendingTempListAfterPublish.
Print Assumptions AguaLPendingTempListAfterPublish.empty
  AguaLPendingTempListAfterPublish.node AguaLPendingTempListAfterPublish.rom
  AguaLPendingTempListAfterPublish.publications.
