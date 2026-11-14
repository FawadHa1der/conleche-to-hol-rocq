(** Source number-boundary interpretation of actual slot_nat.  The slot
    additionally enforces the original key-position progress guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd
 AguaLFrontSlotNatCode AguaLFrontSlotNatExecution Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd
 AguaLFrontSlotNatCode AguaLFrontSlotNatExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSlotNat.
Definition numberSlot input key index :=let ending:=ScanCursorNumber.numEnd input index in
 if Nat.eqb ending index then O else if Nat.ltb key ending then ending else O.
Lemma num_end_bounds input index :
 (index<=ScanCursorNumber.numEnd input index<=Nat.max index(List.length input))%nat.
Proof.
 pose proof(ScanCursor.skip_bounds Scan.isDigit input index)as[Low High].
 unfold ScanCursorNumber.numEnd,ScanCursor.skipDigits.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test end;split;try lia;apply Nat.le_max_l.
Qed.
Theorem number_slot_parsed input key index :numberSlot input key index<>O ->
 (key<numberSlot input key index)%nat /\
 Scan.naiveNum(skipn index input)=Some(ScanCursor.readNat input index 0,skipn(numberSlot input key index)input).
Proof.
 unfold numberSlot;set(e:=ScanCursorNumber.numEnd input index).
 destruct(Nat.eqb e index)eqn:Empty;[contradiction|].
 destruct(Nat.ltb key e)eqn:Progress;[|contradiction].
 intro Nonzero;split;[apply Nat.ltb_lt;exact Progress|].
 pose proof(ScanCursorNumber.number_refines input index)as Parsed.
 unfold ScanCursorNumber.number in Parsed;fold e in Parsed;rewrite Empty in Parsed;cbn[option_map]in Parsed;symmetry;exact Parsed.
Qed.
Local Opaque U W word byte.
Theorem slot_nat_source m key index :Z.of_nat(List.length(bytes m 243))<wordModulus ->
 slotNatValue m key index=W(Z.of_nat(numberSlot(frontInput m)(Z.to_nat(U key))(Z.to_nat(U index)))).
Proof.
 intro Size;unfold slotNatValue;rewrite num_end_source by exact Size.
 set(input:=frontInput m);set(i:=Z.to_nat(U index));set(k:=Z.to_nat(U key));set(e:=ScanCursorNumber.numEnd input i).
 assert(Length:List.length input=List.length(bytes m 243))by(unfold input,frontInput;apply length_map).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Key:Z.of_nat k=U key)by(unfold k;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 destruct(num_end_bounds input i)as[Low High];fold e in Low,High.
 assert(Bound:0<=Z.of_nat e<wordModulus).
 { pose proof(U_range index);destruct(Nat.max_spec i(List.length input))as[[Order Max]|[Order Max]];rewrite Max in High;lia. }
 rewrite(word_constant_value(Z.of_nat e)Bound),<-Index,<-Key,natural_eqb,natural_ltb.
 unfold numberSlot;fold e;destruct(Nat.eqb e i), (Nat.ltb k e);reflexivity.
Qed.
Theorem slot_nat_source_invoke p fuel name numName digitsName s key index values final :
 lookup p name=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[key;index]s=Ok(values,final) ->
 values=[W(Z.of_nat(numberSlot(frontInput(heap s))(Z.to_nat(U key))(Z.to_nat(U index))))] /\ final=s.
Proof.
 intros Lookup Number Digits Size Run;destruct(slot_nat_invoke p fuel name numName digitsName s key index values final Lookup Number Digits Run)as[Values Final].
 rewrite slot_nat_source in Values by exact Size;auto.
Qed.
Print Assumptions number_slot_parsed.
Print Assumptions slot_nat_source_invoke.
End AguaLFrontSourceSlotNat.
