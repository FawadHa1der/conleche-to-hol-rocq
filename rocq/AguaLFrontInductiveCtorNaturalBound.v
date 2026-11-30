(** The constructor's original member dispatch derives the actual bounded
    ind_num call; no numeric-size premise is added to the source input. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObjectReaders
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth AguaLFrontInductiveNumCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveArithmeticBounds.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth AguaLFrontInductiveNumCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveArithmeticBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorNaturalBound.
Theorem ind_ctor_natural_bound p fuel s base position key start index value ending returned final:
 IndRuleLookups p->ctorNaturalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke p(exec p fuel)"ind_member"[W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 Z.of_nat value<1000000000000000000.
Proof.
 intros[Member Slot Numeric SlotNatural Number Digits Read Put]Key Size Bounds Parsed Run.
 destruct(ctor_natural_dispatch key index Key)as[Index[Offset Meaning]].
 destruct(ind_member_leaf_call p fuel "ind_member" s(W 1)base(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat start))
 IndLeafNatural(W(Z.of_nat(ctorNaturalOffset index)))(W 0)returned final Member Slot Meaning Run)
 as[remaining[values[Fuel[Call Returned]]]].
 cbn[indLeafName indLeafArgs indLeafCode]in Call.
 destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact Numeric|exact Call]|].
 eapply ind_num_bound;[exact Numeric|exact SlotNatural|exact Number|exact Digits|exact Read|exact Put|exact Size|exact Bounds|exact Parsed|exact Call].
Qed.
Theorem ind_ctor_optional_bound p fuel s base position key start index value ending returned final:
 IndRuleLookups p->ctorOptionalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke p(exec p fuel)"ind_member"[W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 Z.of_nat value<1000000000000000000.
Proof.
 intros[Member Slot Numeric SlotNatural Number Digits Read Put]Key Size Bounds Parsed Run.
 destruct(ctor_optional_dispatch key index Key)as[Index Meaning].
 destruct(ind_member_leaf_call p fuel "ind_member" s(W 1)base(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat start))
 IndLeafOptional(W(Z.of_nat(ctorOptionalOffset index)))(W 0)returned final Member Slot Meaning Run)
 as[remaining[values[Fuel[Call Returned]]]].
 cbn[indLeafName indLeafArgs indLeafCode]in Call.
 destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact Numeric|exact Call]|].
 eapply ind_num_bound;[exact Numeric|exact SlotNatural|exact Number|exact Digits|exact Read|exact Put|exact Size|exact Bounds|exact Parsed|exact Call].
Qed.
End AguaLFrontInductiveCtorNaturalBound.
Print Assumptions AguaLFrontInductiveCtorNaturalBound.ind_ctor_natural_bound.
