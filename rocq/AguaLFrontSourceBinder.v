(** Complete actual binder-info scanner agrees with the source spelling
    switch, including failure, with only the physical input-size bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBinderCode AguaLFrontBinderExecution AguaLFrontSourceMatchSlices AguaLFrontSourceBool
 ScanTypes ScanCursor ScanCursorLiteral ScanCursorBinderInfo.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBinderCode AguaLFrontBinderExecution AguaLFrontSourceMatchSlices AguaLFrontSourceBool ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBinder.
Definition binderSourceChoice b i :nat:=
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "default""")0 then i+9 else
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "implicit""")0 then i+10 else
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "strictImplicit""")0 then i+16 else
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "instImplicit""")0 then i+14 else 0.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem binder_choice_source m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 U index+1<wordModulus ->
 binderChoice m index binderCases=W(Z.of_nat(binderSourceChoice(frontInput m)(Z.to_nat(U index)))).
Proof.
 intros Size Room;cbn[binderChoice binderCases].
 rewrite default_literal,implicit_literal,strict_literal,instance_literal by exact Size.
 rewrite !match_word_nonzero.
 assert(Cursor:Z.to_nat(U(add index(W 1)))=(Z.to_nat(U index)+1)%nat).
 { change(Z.to_nat(U(add index(W(Z.of_nat 1))))=(Z.to_nat(U index)+1)%nat).
   apply add_natural;exact Room. }
 rewrite !Cursor.
 unfold binderSourceChoice.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test end;
 try reflexivity;first[apply(index_add_word index 9)|apply(index_add_word index 10)|
 apply(index_add_word index 16)|apply(index_add_word index 14)].
Qed.
Theorem binder_source m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 binderValue m index=W(Z.of_nat(ScanCursorBinderInfo.scanBinderInfo(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;unfold binderValue,ScanCursorBinderInfo.scanBinderInfo.
 unfold len8;rewrite word_constant_value by lia.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(U_range index)as Index.
 destruct(U index<?Z.of_nat(List.length(AguaL.bytes m 243)))eqn:Inside.
 - apply Z.ltb_lt in Inside.
   rewrite word_eq_natural by(unfold wordModulus;lia);rewrite byte_natural.
   change(Z.to_nat 34)with 34%nat.
   destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34);cbn[negb];[|reflexivity].
   apply binder_choice_source;[exact Size|lia].
 - apply Z.ltb_ge in Inside;unfold ScanCursor.byteAt.
   rewrite nth_overflow by lia;reflexivity.
Qed.
Theorem binder_source_invoke p fuel name matchName s index values final :
 lookup p name=Some(exactBinder matchName) ->lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorBinderInfo.scanBinderInfo(frontInput(heap s))(Z.to_nat(U index))))] /\ final=s.
Proof.
 intros Lookup Match Size Run;destruct(binder_invoke p fuel name matchName s index values final Lookup Match Run)as[Values Same].
 rewrite binder_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceBinder.
Print Assumptions AguaLFrontSourceBinder.binder_source_invoke.
