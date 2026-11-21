From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory Scan AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSimpleValues AguaLFrontInductiveCtorValues
 AguaLFrontInductiveCtorSeenUpdate AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSimpleValues AguaLFrontInductiveCtorValues
 AguaLFrontInductiveCtorSeenUpdate AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSeenSimple.
Local Opaque U W add.
Theorem ctor_seen_boolean m final base seen record (flag:bool):
 CtorSeen m base seen record->RecordPreserved m final base(W 10)->
 readWord final(tier0 70)(add base(W 3))=(if flag then W 1 else W 0)->
 (forall other,U other<10->W 3<>other->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 CtorSeen final base(Nat.lor seen 4)(Scan.set_ctorIsUnsafe flag record).
Proof.
 intros Seen Preserved Read Other.
 apply(ctor_seen_update m final base seen record 2 (Scan.set_ctorIsUnsafe flag record) Seen Preserved).
 - unfold CtorFieldStored;rewrite ctor_boolean_field_value;exact Read.
 - intros field Bound Different;apply ctor_boolean_field_other;[exact Bound|congruence].
 - intros field Bound Different;split.
   + apply Other.
     * rewrite rec_offset_word;pose proof(ctor_field_offset_bound field Bound);lia.
     * change(W(Z.of_nat 3)<>W(Z.of_nat(ctorFieldOffset field)));apply rec_offsets_different;
       [lia|pose proof(ctor_field_offset_bound field Bound);lia|apply ctor_boolean_offset_other;[exact Bound|congruence]].
   + intro Optional;destruct field as[|[|field]];[| |lia].
     * change(readWord final(tier0 70)(add base(W 7))=readWord m(tier0 70)(add base(W 7)));apply Other;
       [change(7<10);lia|intro Equal;apply(f_equal U)in Equal;change(3=7)in Equal;lia].
     * change(readWord final(tier0 70)(add base(W 9))=readWord m(tier0 70)(add base(W 9)));apply Other;
       [change(9<10);lia|intro Equal;apply(f_equal U)in Equal;change(3=9)in Equal;lia].
Qed.
Theorem ctor_seen_parameters m final base seen record pointer values:
 CtorSeen m base seen record->RecordPreserved m final base(W 10)->
 readWord final(tier0 70)(add base(W 1))=pointer->ListPointer final pointer values->
 (forall other,U other<10->W 1<>other->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 CtorSeen final base(Nat.lor seen 8)(ctorParametersSet record values).
Proof.
 intros Seen Preserved Read Pointer Other.
 apply(ctor_seen_update m final base seen record 3 (ctorParametersSet record values) Seen Preserved).
 - unfold CtorFieldStored;rewrite ctor_parameters_field_value;exists pointer;split;assumption.
 - intros field Bound Different;apply ctor_parameters_field_other;[exact Bound|congruence].
 - intros field Bound Different;split.
   + apply Other.
     * rewrite rec_offset_word;pose proof(ctor_field_offset_bound field Bound);lia.
     * change(W(Z.of_nat 1)<>W(Z.of_nat(ctorFieldOffset field)));apply rec_offsets_different;
       [lia|pose proof(ctor_field_offset_bound field Bound);lia|apply ctor_parameters_offset_other;[exact Bound|congruence]].
   + intro Optional;destruct field as[|[|field]];[| |lia].
     * change(readWord final(tier0 70)(add base(W 7))=readWord m(tier0 70)(add base(W 7)));apply Other;
       [change(7<10);lia|intro Equal;apply(f_equal U)in Equal;change(1=7)in Equal;lia].
     * change(readWord final(tier0 70)(add base(W 9))=readWord m(tier0 70)(add base(W 9)));apply Other;
       [change(9<10);lia|intro Equal;apply(f_equal U)in Equal;change(1=9)in Equal;lia].
Qed.
End AguaLFrontInductiveCtorSeenSimple.
Print Assumptions AguaLFrontInductiveCtorSeenSimple.ctor_seen_parameters.
