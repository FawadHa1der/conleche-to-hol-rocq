(** Actual class-table scanning agrees with the indexed source scanner,
    including an incoming cursor at or beyond the end of input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontInputSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontHasEscapeSlice
  AguaLFrontSkipCode AguaLFrontSkipCount AguaLFrontSkipExecution Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontInputSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontHasEscapeSlice
  AguaLFrontSkipCode AguaLFrontSkipCount AguaLFrontSkipExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSkip.
Local Opaque word byte U W B UB len8 escapeScan.
Lemma skip_count_source p input :
 skipCount p input=List.length(Scan.takeWhile p(map(fun b=>Z.to_nat(UB b))input)).
Proof.
 induction input as[|b rest IH];[reflexivity|].
 cbn[skipCount map Scan.takeWhile];destruct(p(Z.to_nat(UB b)));cbn[List.length];congruence.
Qed.
Theorem skip_source p m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 skipValue m(skipClasses p)index=W(Z.of_nat(ScanCursor.skip p(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;unfold skipValue;rewrite input_length_word by exact Size.
 destruct(U index<?Z.of_nat(List.length(bytes m 243)))eqn:Inside.
 - apply Z.ltb_lt in Inside;apply U_injective.
   rewrite skip_scan_count by(rewrite input_length_word by exact Size;lia).
   rewrite skip_count_source,<-front_remaining_slice.
   unfold frontRemaining;rewrite input_length_word by exact Size;rewrite Nat2Z.id.
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
   rewrite firstn_all2 by(rewrite Length;lia).
   rewrite word_constant_value.
   + rewrite ScanCursor.skip_index,Nat2Z.inj_add,Z2Nat.id by apply(U_range _);reflexivity.
   + destruct(ScanCursor.skip_bounds p(frontInput m)(Z.to_nat(U index)))as[Low High].
     rewrite Nat.max_r in High by(rewrite Length;pose proof(U_range index);lia);rewrite Length in High;lia.
 - apply Z.ltb_ge in Inside;rewrite ScanCursor.skip_equation.
   assert(Outside:Nat.ltb(Z.to_nat(U index))(List.length(frontInput m))=false).
   { apply Nat.ltb_ge;unfold frontInput;rewrite length_map;pose proof(U_range index);lia. }
   rewrite Outside,Z2Nat.id by apply(U_range _);symmetry;apply W_U.
Qed.
Theorem skip_source_invoke p fuel classes name predicate state index values final :
 classes=skipClasses predicate -> lookup p name=Some(exactSkip classes) ->
 Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
 invoke p(exec p fuel)name[index]state=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursor.skip predicate(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof.
 intros Classes Lookup Size Run;subst classes.
 destruct(skip_invoke p fuel(skipClasses predicate)name state index values final Lookup Run)as[Values Final].
 rewrite skip_source in Values by exact Size;auto.
Qed.
Print Assumptions skip_source_invoke.
End AguaLFrontSourceSkip.
