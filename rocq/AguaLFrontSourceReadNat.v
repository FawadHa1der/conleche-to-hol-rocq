(** Exact source readNatAt on the actual non-sentinel accepted path.
    The real ConAgua 18-digit restriction is derived from acceptance;
    no equivalence is claimed for the source unbounded fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontSourceDecimalSlice AguaLFrontDecimalIntervals
 Scan ScanCursor ScanCursorWord ScanDecimalWord.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontSourceDecimalSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceReadNat.
Local Opaque U W UB B word byte.
Theorem read_nat_accepted_source p fuel name state index ending value final start count :
 lookup p name=Some exactReadNat ->
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (start+count<=List.length(bytes(heap state)243))%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes(heap state)243)(B 0))<=57) ->
 invoke p(exec p fuel)name[index;ending]state=Ok([value],final) ->
 value<>W 18446744073709551615 ->
 (count<=18)%nat /\ Z.to_nat(U value)=ScanCursorWord.readNatAt(frontInput(heap state))start(start+count) /\ final=state.
Proof.
 intros Lookup Index Ending Bounds Digits Run Accepted.
 destruct(read_nat_invoke p fuel name state index ending[value]final Lookup Run)as[result[Model[Values Final]]].
 injection Values as Value;subst result.
 pose proof(read_nat_model_digits fuel(heap state)index ending value start count Index Ending Digits Model)as Exact.
 destruct(U(add index(W 18))<?U ending)eqn:Long;[contradiction|].
 assert(Short:(count<=18)%nat).
 { apply Z.ltb_ge in Long;rewrite add_unsigned in Long;change(U(W 18))with 18 in Long.
   pose proof(Z.mod_le(U index+18)wordModulus ltac:(pose proof(U_range index);lia)ltac:(unfold wordModulus;lia));lia. }
 split;[exact Short|split;[|exact Final]].
 rewrite Exact,decimal_source_slice by assumption.
 assert(Word:Z.of_nat(Scan.digitsVal(firstn count(skipn start(frontInput(heap state)))) )<wordModulus).
 { rewrite <-decimal_source_slice by assumption.
   apply (proj2(AguaLFrontDecimalIntervals.decimal_value_short(bytes(heap state)243)start count Short Digits)). }
 rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id.
 unfold ScanCursorWord.readNatAt;replace(start+count-start)%nat with count by lia.
 rewrite(proj2(Nat.leb_le count 18)Short),ScanCursorWord.readNat64_slice.
 replace(start+count-start)%nat with count by lia.
 rewrite ScanDecimalWord.short_digits_to_nat.
 - reflexivity.
 - apply source_slice_digits;assumption.
 - rewrite length_firstn;pose proof(Nat.le_min_l count(List.length(skipn start(frontInput(heap state)))));lia.
Qed.
(** Long source numbers use the unbounded source fallback, whereas the
    actual staged reader returns the distinguished NONE word.  The endpoint
    coordinate itself supplies all the needed no-wrap bounds. *)
Theorem read_nat_long_rejected p fuel name state index ending values final start count :
 lookup p name=Some exactReadNat ->
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (18<count)%nat ->
 invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
 values=[W 18446744073709551615] /\ final=state.
Proof.
 intros Lookup Index Ending Long Run.
 destruct(read_nat_invoke p fuel name state index ending values final Lookup Run)as[value[Model[Values Final]]].
 assert(Guard:(U(add index(W 18))<?U ending)=true).
 { apply Z.ltb_lt;rewrite add_unsigned;change(U(W 18))with 18.
   rewrite Z.mod_small;pose proof(U_range ending);lia. }
 unfold readNatModel in Model;rewrite Guard in Model;injection Model as Value;subst value;auto.
Qed.
Theorem source_long_fallback input start count : (18<count)%nat ->
 ScanCursorWord.readNatAt input start(start+count)=ScanCursor.readNat input start 0.
Proof.
 intro Long;unfold ScanCursorWord.readNatAt;replace(start+count-start)%nat with count by lia.
 rewrite(proj2(Nat.leb_gt count 18)Long);reflexivity.
Qed.
Print Assumptions read_nat_long_rejected.
Print Assumptions read_nat_accepted_source.
End AguaLFrontSourceReadNat.
