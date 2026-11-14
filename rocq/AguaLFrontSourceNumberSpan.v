(** Successful source number boundaries provide the physical digit-span
    facts needed to interpret the actual packed/scalar numeric payload. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceSlotNat
 AguaLFrontSourceSubEnd Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceSlotNat AguaLFrontSourceSubEnd.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNumberSpan.
Lemma take_while_at p input j:(j<List.length(Scan.takeWhile p input))%nat ->p(nth j input 0%nat)=true.
Proof.
 revert j;induction input as[|c rest IH];intros j Inside;[cbn in Inside;lia|].
 cbn[Scan.takeWhile]in Inside;destruct(p c)eqn:Head;[|cbn in Inside;lia].
 destruct j as[|j];[exact Head|cbn[nth];apply IH;cbn[List.length]in Inside;lia].
Qed.
Lemma skip_digits_at input i j:(i<=j<ScanCursor.skipDigits input i)%nat ->
 Scan.isDigit(nth j input 0%nat)=true.
Proof.
 unfold ScanCursor.skipDigits;rewrite ScanCursor.skip_index;intro Range.
 pose proof(take_while_at Scan.isDigit(skipn i input)(j-i)ltac:(lia))as Digit.
 rewrite nth_skipn in Digit;replace(i+(j-i))%nat with j in Digit by lia;exact Digit.
Qed.
Lemma number_end_skip input i:ScanCursorNumber.numEnd input i<>i ->
 ScanCursorNumber.numEnd input i=ScanCursor.skipDigits input i.
Proof.
 unfold ScanCursorNumber.numEnd;destruct(Nat.eqb(ScanCursor.skipDigits input i)i);
 [contradiction|destruct(Nat.eqb(ScanCursor.byteAt input i)48&&negb(Nat.eqb(ScanCursor.skipDigits input i)(i+1)));[contradiction|reflexivity]].
Qed.
Lemma number_slot_end input position i:numberSlot input position i<>O ->
 numberSlot input position i=ScanCursor.skipDigits input i.
Proof.
 unfold numberSlot;destruct(Nat.eqb(ScanCursorNumber.numEnd input i)i)eqn:Empty;[contradiction|].
 destruct(Nat.ltb position(ScanCursorNumber.numEnd input i));[intro Nonzero;apply number_end_skip;apply Nat.eqb_neq;exact Empty|contradiction].
Qed.
Theorem number_slot_digits m position i:
 numberSlot(frontInput m)position i<>O ->forall j,
 (i<=j<numberSlot(frontInput m)position i)%nat ->48<=UB(nth j(bytes m 243)(B 0))<=57.
Proof.
 intros Nonzero j Range;rewrite(number_slot_end(frontInput m)position i Nonzero)in Range.
 pose proof(skip_digits_at(frontInput m)i j Range)as Digit.
 unfold Scan.isDigit in Digit;apply andb_true_iff in Digit as[Low High];apply Nat.leb_le in Low,High.
 pose proof(front_input_nth m j)as Byte;rewrite getD_natural in Byte;lia.
Qed.
Theorem number_slot_span m position i:
 numberSlot(frontInput m)position i<>O ->
 (i<numberSlot(frontInput m)position i<=List.length(bytes m 243))%nat /\
 forall j,(i<=j<numberSlot(frontInput m)position i)%nat ->48<=UB(nth j(bytes m 243)(B 0))<=57.
Proof.
 intro Nonzero;split;[|apply number_slot_digits;exact Nonzero].
 pose proof(number_slot_bounds(frontInput m)position i Nonzero)as Bounds;
 unfold frontInput in Bounds;rewrite length_map in Bounds;exact Bounds.
Qed.
End AguaLFrontSourceNumberSpan.
Print Assumptions AguaLFrontSourceNumberSpan.number_slot_span.
