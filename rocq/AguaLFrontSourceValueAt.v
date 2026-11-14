(** Exact source valueAt after a valid key terminator.  The physical checked
    colon test supplies the reached second-addition no-wrap bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd AguaLFrontHasEscapeSlice
 AguaLFrontValueAtCode AguaLFrontValueAtExecution Scan ScanCursor ScanCursorValue.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd AguaLFrontHasEscapeSlice
 AguaLFrontValueAtCode AguaLFrontValueAtExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceValueAt.
Local Opaque U W B UB word byte len8.
Theorem value_at_source m index ending : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 U ending<Z.of_nat(List.length(bytes m 243)) ->
 valueAtValue m index ending=W(Z.of_nat(ScanCursorValue.valueAt(frontInput m)(Z.to_nat(U index))(Z.to_nat(U ending)))).
Proof.
 intros Size Key;unfold valueAtValue,whitespaceClasses.
 rewrite(skip_source whitespaceByte m(add ending(W 1))Size).
 assert(Next:U(add ending(W 1))=Z.of_nat(Z.to_nat(U ending)+1)).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;pose proof(U_range ending);lia. }
 rewrite Next,Nat2Z.id.
 change whitespaceByte with Scan.isWs.
 set(input:=frontInput m);set(ke:=Z.to_nat(U ending));set(q:=ScanCursor.skipWs input(ke+1)).
 assert(Length:List.length input=List.length(bytes m 243))by(unfold input,frontInput;apply length_map).
 assert(KeyBound:(ke<List.length input)%nat)by(unfold ke;pose proof(U_range ending);lia).
 pose proof(ScanCursor.skip_bounds Scan.isWs input(ke+1))as[Low High];change((ke+1<=q)%nat)in Low;change((q<=Nat.max(ke+1)(List.length input))%nat)in High.
 rewrite Nat.max_r in High by lia.
 assert(Qword:0<=Z.of_nat q<wordModulus)by lia.
 change(ScanCursor.skip Scan.isWs input(ke+1))with q.
 rewrite(word_constant_value(Z.of_nat q)Qword),input_length_word by exact Size.
 rewrite <-Length,natural_ltb.
 assert(Byte:UB(getD(B 0)(bytes m 243)(Z.of_nat q))=Z.of_nat(ScanCursor.byteAt input q)).
 { unfold ScanCursor.byteAt,input;symmetry;apply front_input_nth. }
 rewrite Byte;change 58 with(Z.of_nat 58)at 1;rewrite natural_eqb.
 unfold ScanCursorValue.valueAt;fold input ke q.
 destruct(Nat.ltb q(List.length input))eqn:Inside;cbn[andb].
 - apply Nat.ltb_lt in Inside.
   destruct(Nat.eqb(ScanCursor.byteAt input q)58)eqn:Colon.
   + rewrite skip_source by exact Size.
     assert(NextQ:U(add(W(Z.of_nat q))(W 1))=Z.of_nat(q+1)).
     { rewrite add_unsigned,(word_constant_value(Z.of_nat q)Qword);change(U(W 1))with 1;rewrite Z.mod_small;lia. }
     rewrite NextQ,Nat2Z.id;reflexivity.
   + rewrite Z2Nat.id by apply(U_range _);symmetry;apply W_U.
 - apply Nat.ltb_ge in Inside.
   assert(Empty:ScanCursor.byteAt input q=0%nat)by(unfold ScanCursor.byteAt;rewrite nth_overflow by lia;reflexivity).
   rewrite Empty;cbn[Nat.eqb];rewrite Z2Nat.id by apply(U_range _);symmetry;apply W_U.
Qed.
Theorem value_at_source_invoke p fuel name skipName s index ending values final :
 lookup p name=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorValue.valueAt(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U ending))))] /\ final=s.
Proof.
 intros Lookup Skip Size Key Run;destruct(value_at_invoke p fuel name skipName s index ending values final Lookup Skip Run)as[Values Final].
 rewrite value_at_source in Values by assumption;auto.
Qed.
Print Assumptions value_at_source_invoke.
End AguaLFrontSourceValueAt.
