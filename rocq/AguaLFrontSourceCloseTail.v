(** The actual closing scanner's checked tail agrees with the source
    scanner at a critical byte, including modular lookahead and escapes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontHasEscapeSlice AguaLFrontStrCloseCode AguaLFrontStrCloseInput
  ScanCursor ScanCursorStringEnd AguaLFrontSourceCloseEquation.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontHasEscapeSlice AguaLFrontStrCloseCode AguaLFrontStrCloseInput AguaLFrontSourceCloseEquation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCloseTail.
Local Opaque word byte U W B UB add sub.
Lemma close_byte_eqb m index n : 0<=n<wordModulus ->
  eqb(strCloseByte m index)(W n)=Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))(Z.to_nat n).
Proof.
  intro Range;unfold eqb;rewrite close_byte_unsigned,word_constant_value by exact Range;unfold ScanCursor.byteAt.
  destruct(Z.of_nat(nth(Z.to_nat(U index))(frontInput m)0%nat)=?n)eqn:Z;
    destruct(Nat.eqb(nth(Z.to_nat(U index))(frontInput m)0%nat)(Z.to_nat n))eqn:N;try reflexivity;
    apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;lia.
Qed.
Lemma close_add_index index n : 0<=n -> U index+n<wordModulus ->
  U(add index(W n))=U index+n /\ Z.to_nat(U(add index(W n)))=(Z.to_nat(U index)+Z.to_nat n)%nat.
Proof.
  intros Nonnegative Fits;rewrite add_unsigned,word_constant_value by(pose proof(U_range index);lia).
  rewrite Z.mod_small by(pose proof(U_range index);lia);split;[reflexivity|apply Z2Nat.inj_add;pose proof(U_range index);lia].
Qed.
Theorem source_close_tail m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  (U index<U(len8 m 243) ->
    let c:=ScanCursor.byteAt(frontInput m)(Z.to_nat(U index))in
    (c<32)%nat \/ c=34%nat \/ c=92%nat) ->
  match strCloseTailModel m index with
  | CloseDone value=>value=W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index))))
  | CloseNext next=>ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index))=
    ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U next))
  end.
Proof.
  intros Size Stop;unfold strCloseTailModel;rewrite input_length_word by exact Size.
  assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
  destruct(U index<?Z.of_nat(List.length(bytes m 243)))eqn:Before;[|reflexivity].
  apply Z.ltb_lt in Before.
  assert(Inside:(Z.to_nat(U index)<List.length(frontInput m))%nat)by(pose proof(U_range index);lia).
  specialize(Stop ltac:(rewrite input_length_word by exact Size;exact Before)).
  assert(Quote:eqb(strCloseByte m index)(W 34)=Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34).
  { apply close_byte_eqb;unfold wordModulus;lia. }
  assert(Slash:eqb(strCloseByte m index)(W 92)=Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))92).
  { apply close_byte_eqb;unfold wordModulus;lia. }
  rewrite Quote,Slash;rewrite(source_close_equation (frontInput m)(Z.to_nat(U index))),
    (proj2(Nat.ltb_lt _ _)Inside).
  destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34)eqn:IsQuote.
  - rewrite Z2Nat.id by apply(U_range _);symmetry;apply W_U.
  - destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))92)eqn:IsSlash.
    + destruct(close_add_index index 1 ltac:(lia)ltac:(lia))as[Next NextNat].
      assert(NextNat':Z.to_nat(U(add index(W 1)))=Datatypes.S(Z.to_nat(U index)))by lia.
      rewrite Next.
      assert(NextTest:(U index+1<?Z.of_nat(List.length(bytes m 243)))=
        Nat.ltb(Datatypes.S(Z.to_nat(U index)))(List.length(frontInput m))).
      { destruct(U index+1<?Z.of_nat(List.length(bytes m 243)))eqn:Z;
          destruct(Nat.ltb(Datatypes.S(Z.to_nat(U index)))(List.length(frontInput m)))eqn:N;try reflexivity;
          apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;pose proof(U_range index);lia. }
      rewrite NextTest;destruct(Nat.ltb(Datatypes.S(Z.to_nat(U index)))(List.length(frontInput m)))eqn:NextInside;[|reflexivity].
      rewrite close_byte_unsigned,NextNat',word_constant_value by(unfold wordModulus;lia).
      assert(Control:(Z.of_nat(nth(Datatypes.S(Z.to_nat(U index)))(frontInput m)0%nat)<?32)=
        Nat.ltb(ScanCursor.byteAt(frontInput m)(Datatypes.S(Z.to_nat(U index))))32).
      { unfold ScanCursor.byteAt;destruct(Z.of_nat(nth(Datatypes.S(Z.to_nat(U index)))(frontInput m)0%nat)<?32)eqn:Z;
          destruct(Nat.ltb(nth(Datatypes.S(Z.to_nat(U index)))(frontInput m)0%nat)32)eqn:N;try reflexivity;
          apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;lia. }
      rewrite Control;destruct(Nat.ltb(ScanCursor.byteAt(frontInput m)(Datatypes.S(Z.to_nat(U index))))32);[reflexivity|].
      apply Nat.ltb_lt in NextInside;destruct(close_add_index index 2 ltac:(lia)ltac:(pose proof(U_range index);lia))as[Advance AdvanceNat].
      rewrite AdvanceNat;f_equal;lia.
    + apply Nat.eqb_neq in IsQuote,IsSlash;cbn zeta in Stop.
      assert(Control:(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index))<32)%nat)by tauto.
      rewrite(proj2(Nat.ltb_lt _ _)Control);reflexivity.
Qed.
Print Assumptions source_close_tail.
End AguaLFrontSourceCloseTail.
