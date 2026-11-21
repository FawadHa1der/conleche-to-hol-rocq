(** The actual sentinel check discharges the numeric interpretation
    condition, yielding the exact source natural and exact stored word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontReadNatValue AguaLFrontSourcePayloadNatural AguaLFrontDeclNaturalSource
 AguaLFrontInductiveNumCode AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 ScanCursorResult ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontReadNatValue AguaLFrontSourcePayloadNatural AguaLFrontDeclNaturalSource
 AguaLFrontInductiveNumCode AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNumSource.
Local Opaque word byte U W eqb invoke exec bound add set64 slotNatValue readNatValue.
Theorem ind_num_source p fuel name s kind base position index reader offset returned final value ending:
 lookup p name=Some exactIndNum->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 lookup p "fld_put"=Some exactIndFieldPut->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success value ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name
 [kind;base;W(Z.of_nat position);W(Z.of_nat index);reader;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 heap final=indNumMemory(heap s)kind base reader offset(W(Z.of_nat value)).
Proof.
 intros Lookup Slot Number Digits Read Put Size Bounds Parsed Run.
 destruct(ind_num_execution p fuel name s kind base(W(Z.of_nat position))(W(Z.of_nat index))reader offset returned final
 Lookup Slot Number Digits Read Put Run)as(Returned & Locals & NonSentinel & Heap).
 pose proof(declaration_natural_payload(heap s)position index value ending Size Bounds Parsed)as Meaning.
 specialize(Meaning NonSentinel).
 assert(Value:readNatValue(heap s)(W(Z.of_nat index))(slotNatValue(heap s)(W(Z.of_nat position))(W(Z.of_nat index)))=W(Z.of_nat value)).
 { rewrite <-Meaning,Z2Nat.id by apply U_range;apply eq_sym,W_U. }
 assert(Range:Z.of_nat value<wordModulus).
 { rewrite <-Meaning,Z2Nat.id by apply U_range;apply U_range. }
 rewrite(declaration_natural_endpoint(heap s)position index value ending Size Bounds Parsed)in Returned.
 rewrite Value in Heap;repeat split;assumption.
Qed.
End AguaLFrontInductiveNumSource.
Print Assumptions AguaLFrontInductiveNumSource.ind_num_source.
