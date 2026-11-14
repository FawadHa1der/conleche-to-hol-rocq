(** Exact leading-zero rejection in actual num_end, with the modular
    successor justified only after a nonempty digit scan. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution AguaLFrontSourceSkip
  Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution AguaLFrontSourceSkip.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNumEnd.
Local Opaque word byte U W B UB add skipValue.
Lemma natural_eqb x y : (Z.of_nat x=?Z.of_nat y)=Nat.eqb x y.
Proof. destruct(Z.of_nat x=?Z.of_nat y)eqn:Z,(Nat.eqb x y)eqn:N;try reflexivity;
 apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;lia. Qed.
Theorem num_end_source m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 numEndValue m index=W(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;unfold numEndValue,decimalClasses;rewrite skip_source by exact Size.
 change decimalByte with Scan.isDigit.
 set(i:=Z.to_nat(U index));set(b:=frontInput m);set(e:=ScanCursor.skip Scan.isDigit b i).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length b=List.length(bytes m 243))by(unfold b,frontInput;apply length_map).
 destruct(ScanCursor.skip_bounds Scan.isDigit b i)as[Low High];change(i<=e)%nat in Low;change(e<=Nat.max i(List.length b))%nat in High.
 assert(Ebound:0<=Z.of_nat e<wordModulus).
 { pose proof(U_range index);destruct(Nat.max_spec i(List.length b))as[[Order Max]|[Order Max]];rewrite Max in High;lia. }
 change(U(W(Z.of_nat e))=?U index)with(U(W(Z.of_nat e))=?U index).
 rewrite(word_constant_value(Z.of_nat e)Ebound),<-Index,natural_eqb.
 unfold ScanCursorNumber.numEnd,ScanCursor.skipDigits;fold b i e.
 destruct(Nat.eqb e i)eqn:Empty.
 - rewrite Index; symmetry;apply W_U.
 - apply Nat.eqb_neq in Empty.
   assert(Inside:(i<List.length b)%nat).
   { destruct(le_dec(List.length b)i)as[Outside|Inside];[rewrite Nat.max_l in High by exact Outside;lia|lia]. }
   assert(Successor:U(add index(W 1))=Z.of_nat(i+1)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by(rewrite <-Index;unfold wordModulus in *;lia);lia. }
   rewrite Successor,natural_eqb.
   assert(Byte:UB(getD(B 0)(bytes m 243)(Z.of_nat i))=Z.of_nat(ScanCursor.byteAt b i)).
   { unfold ScanCursor.byteAt,b;symmetry;apply front_input_nth. }
   rewrite Byte;change 48 with (Z.of_nat 48) at 1;rewrite natural_eqb.
   destruct(Nat.eqb(ScanCursor.byteAt b i)48&&negb(Nat.eqb e(i+1)));[rewrite Index;symmetry;apply W_U|reflexivity].
Qed.
Theorem num_end_source_invoke p fuel name digitsName state index values final :
 lookup p name=Some(exactNumEnd digitsName) -> lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
 invoke p(exec p fuel)name[index]state=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorNumber.numEnd(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof.
 intros Lookup Digits Size Run;destruct(num_end_invoke p fuel name digitsName state index values final Lookup Digits Run)as[Values Final].
 rewrite num_end_source in Values by exact Size;auto.
Qed.
Print Assumptions num_end_source_invoke.
End AguaLFrontSourceNumEnd.
