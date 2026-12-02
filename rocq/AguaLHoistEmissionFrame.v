(** Output writes occur after the target and linked-list slices.  The
    actual chain loop's post-write next-pointer read therefore retains
    its source meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaWriteRecordValue AguaLBceState AguaLHoistIndexWords AguaLHoistBucketGeometry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaWriteRecordValue AguaLBceState AguaLHoistIndexWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEmissionFrame.
Definition Capacity m out size:=U out+Z.of_nat size<wordModulus/\
 U out+Z.of_nat size<=Z.of_nat(List.length(words m(tier0 200))).
Definition Before out before after:=forall address,U address<U out->
 readWord after(tier0 200)address=readWord before(tier0 200)address.
Local Opaque U W add set64 readWord.
Theorem capacity_write m out size address value:
 Capacity m out size->Capacity(set64 m(tier0 200)address value)out size.
Proof. intros[Small Room];split;[exact Small|rewrite size_set64;exact Room]. Qed.
Theorem index_unsigned size position:(position<size)%nat->Z.of_nat size<wordModulus->
 U(W(Z.of_nat position))=Z.of_nat position.
Proof. intros Inside Size;rewrite U_W;apply Z.mod_small;lia. Qed.
Theorem output_address m out size cursor:Capacity m out size->U cursor<Z.of_nat size->
 U(add out cursor)=U out+U cursor.
Proof.
 intros[Small Room] Cursor;rewrite add_unsigned;apply Z.mod_small;pose proof(U_range out);pose proof(U_range cursor);lia.
Qed.
Theorem write_before m out size cursor value:Capacity m out size->U cursor<Z.of_nat size->
 Before out m(set64 m(tier0 200)(add out cursor)value).
Proof.
 intros Geometry Cursor address Earlier;apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
 rewrite(output_address m out size cursor Geometry Cursor)in Same;pose proof(U_range cursor);lia.
Qed.
Theorem input_address base out size position:U base+Z.of_nat size<=U out->
 (position<size)%nat->U(add base(W(Z.of_nat position)))<U out.
Proof.
 intros Separate Inside;pose proof(U_range base);pose proof(U_range out).
 assert(Size:Z.of_nat size<wordModulus)by lia.
 rewrite add_unsigned,(index_unsigned size position Inside Size),Z.mod_small;lia.
Qed.
Theorem next_cursor size cursor:U cursor<Z.of_nat size->Z.of_nat size<wordModulus->
 U(add cursor(W 1))=U cursor+1.
Proof.
 intros Cursor Size;rewrite add_unsigned;change((U cursor+1)mod wordModulus=U cursor+1).
 apply Z.mod_small;pose proof(U_range cursor);lia.
Qed.
Theorem input_retained m out size cursor value base position:
 Capacity m out size->U cursor<Z.of_nat size->U base+Z.of_nat size<=U out->(position<size)%nat->
 readWord(set64 m(tier0 200)(add out cursor)value)(tier0 200)(add base(W(Z.of_nat position)))=
 readWord m(tier0 200)(add base(W(Z.of_nat position))).
Proof.
 intros Geometry Cursor Separate Inside;apply(write_before m out size cursor value Geometry Cursor).
 exact(input_address base out size position Separate Inside).
Qed.
End AguaLHoistEmissionFrame.
Print Assumptions AguaLHoistEmissionFrame.input_retained.
