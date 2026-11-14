(** Exact natural/physical correspondence for every member-prefix transition,
    including end of input, whitespace, comma alternation and quoted keys. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontSourceKeyEnd AguaLFrontMemberCode
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberQuote Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontSourceKeyEnd AguaLFrontMemberCode
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberQuote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberStep.
Local Opaque word byte U W B UB add sub eqb.
Lemma index_inside index n : (U index<?Z.of_nat n)=Nat.ltb(Z.to_nat(U index))n.
Proof.
 rewrite <-(Z2Nat.id(U index)ltac:(apply(U_range index)))at 1;apply natural_ltb.
Qed.
Lemma index_successor m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 U index<Z.of_nat(List.length(bytes m 243)) ->
 add index(W 1)=W(Z.of_nat(Datatypes.S(Z.to_nat(U index)))).
Proof.
 intros Size Inside;rewrite <-word_from_id at 1;change 1 with(Z.of_nat 1).
 rewrite add_natural by(pose proof(U_range index);lia);f_equal;f_equal;lia.
Qed.
Theorem member_next_source m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 memberNext m index want=encodeMemberStep(sourceMemberNext(frontInput m)(Z.to_nat(U index))(Z.to_nat(U want))).
Proof.
 intro Size;unfold memberNext,sourceMemberNext;rewrite input_length_word by exact Size.
 rewrite index_inside.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite Length;destruct(Nat.ltb(Z.to_nat(U index))(List.length(bytes m 243)))eqn:Inside;[|reflexivity].
 apply Nat.ltb_lt in Inside;assert(Index:U index<Z.of_nat(List.length(bytes m 243)))by(pose proof(U_range index);lia).
 repeat rewrite word_eq_natural by(unfold wordModulus;lia).
 repeat rewrite byte_natural.
 change(Z.to_nat 32)with 32%nat;change(Z.to_nat 9)with 9%nat;change(Z.to_nat 13)with 13%nat;
 change(Z.to_nat 125)with 125%nat;change(Z.to_nat 44)with 44%nat;change(Z.to_nat 34)with 34%nat;change(Z.to_nat 0)with 0%nat.
 unfold Scan.isWs;rewrite <-orb_assoc.
 rewrite(index_successor m index Size Index),(member_quote_source m index want Size Index).
 repeat match goal with |-context[if ?condition then _ else _]=>destruct condition end;
 cbn [encodeMemberStep encodeMember map];rewrite ?word_from_id;reflexivity.
Qed.
Print Assumptions member_next_source.
End AguaLFrontSourceMemberStep.
