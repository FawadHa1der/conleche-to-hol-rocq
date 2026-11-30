(** The actual optional constructor-index guard compares exact source
    naturals, using the record's proved stored bound and the loop ordinal. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes
 AguaLFrontIdGet AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes
 AguaLFrontIdGet AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorIndex.
Local Opaque U W add eqb ld64.
Theorem ctor_index_check p k s pointer record ordinal signal final:
 CtorStored(heap s)pointer record->locals s 10=pointer->locals s 1=W(Z.of_nat ordinal)->Z.of_nat ordinal<wordModulus->
 step p k viCtorIndex s=Ok(signal,final)->
 signal=Normal/\final=s/\match ctorCidx record with None=>True|Some index=>index=ordinal end.
Proof.
 intros Stored Pointer Ordinal Bound Run.
 pose proof(Stored 0%nat ltac:(lia))as Field;cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in Field.
 unfold viCtorIndex in Run;cbn[step evalC evalE evalCmp evalBin bind]in Run;rewrite Pointer in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 6)))as[flag|error]eqn:FlagRead;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ FlagRead)as Flag.
 destruct(ctorCidx record)as[index|]eqn:Present.
 - destruct Field as[FlagValue[Value IndexBound]].
   change(readWord(heap s)(tier0 70)(add pointer(W 6))=W 1)in FlagValue.
   change(readWord(heap s)(tier0 70)(add pointer(W 7))=W(Z.of_nat index))in Value.
   rewrite FlagValue in Flag;subst flag;change(eqb(W 1)(W 0))with false in Run;cbn[bind]in Run.
   destruct(ld64(heap s)(tier0 70)(add pointer(W 7)))as[actual|error]eqn:ValueRead;cbn[bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ ValueRead)as Actual;rewrite Value in Actual;subst actual;rewrite Ordinal in Run.
   destruct(eqb(W(Z.of_nat index))(W(Z.of_nat ordinal)))eqn:Equal;cbn[bind]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|]].
   apply eqb_spec in Equal;eapply natural_words_equal;[exact IndexBound|exact Bound|exact Equal].
 - change(readWord(heap s)(tier0 70)(add pointer(W 6))=W 0)in Field.
   rewrite Field in Flag;subst flag;rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
   injection Run as Signal Final;subst signal final;auto.
Qed.
End AguaLFrontInductiveCtorIndex.
Print Assumptions AguaLFrontInductiveCtorIndex.ctor_index_check.
