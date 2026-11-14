(** Complete actual Boolean scanner agrees with the direct source parser,
    including false versus failure and the exact returned cursor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontMatchRange AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontSourceMatchSlices ScanTypes ScanCursorLiteral ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontMatchRange AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontSourceMatchSlices ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBool.
Definition boolSourceWords input index :=match ScanCursorResult.scanBool input index with
 |Success flag endpoint=>[W 1;if flag then W 1 else W 0;W(Z.of_nat endpoint)]
 |Failure _ _=>[W 0;W 0;W(Z.of_nat index)]end.
Lemma match_word_nonzero matched :negb(eqb(matchBoolWord matched)(W 0))=matched.
Proof. destruct matched;reflexivity. Qed.
Local Opaque word byte U W B UB add eqb.
Lemma index_word index : index=W(Z.of_nat(Z.to_nat(U index))).
Proof.
 rewrite Z2Nat.id by apply(U_range index);apply U_injective;rewrite U_W,Z.mod_small by apply(U_range index);reflexivity.
Qed.
Lemma index_add_word index n :add index(W(Z.of_nat n))=W(Z.of_nat(Z.to_nat(U index)+n)).
Proof. rewrite(index_word index)at 1;rewrite add_word_constants;f_equal;lia. Qed.
Theorem bool_source m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 boolValue m index=boolSourceWords(frontInput m)(Z.to_nat(U index)).
Proof.
 intro Size;unfold boolValue;rewrite true_literal,false_literal by exact Size.
 rewrite !match_word_nonzero;unfold boolSourceWords,ScanCursorResult.scanBool.
 destruct(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "true")0);
 [|destruct(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "false")0)];cbn.
 - do 3 f_equal;apply(index_add_word index 4).
 - do 3 f_equal;apply(index_add_word index 5).
 - do 3 f_equal;apply index_word.
Qed.
Theorem bool_source_invoke p fuel name matchName s index values final :
 lookup p name=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 values=boolSourceWords(frontInput(heap s))(Z.to_nat(U index)) /\ final=s.
Proof.
 intros Lookup Match Size Run;destruct(bool_invoke p fuel name matchName s index values final Lookup Match Run)as[Values Same].
 rewrite bool_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceBool.
Print Assumptions AguaLFrontSourceBool.bool_source_invoke.
