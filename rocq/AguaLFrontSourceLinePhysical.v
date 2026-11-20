(** Source whitespace and newline checks correspond to real bounded byte
    loads and word cursors. All bounds come from physical input and parsing. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceLineForward
 AguaLFrontLineObjectRun Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceLineForward AguaLFrontLineObjectRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLinePhysical.
Local Opaque word byte U W B UB add skipValue.
Lemma line_input_length m:List.length(frontInput m)=List.length(bytes m 243).
Proof. unfold frontInput;apply length_map. Qed.
Lemma line_source_byte m i:
 Z.of_nat(List.length(bytes m 243))<wordModulus->(i<List.length(frontInput m))%nat->
 ld8 m 243(W(Z.of_nat i))=Ok(W(Z.of_nat(ScanCursor.byteAt(frontInput m)i))).
Proof.
 intros Size Inside;rewrite line_input_length in Inside.
 unfold ld8;rewrite word_constant_value by lia.
 destruct(@getZ_exists_bound _ (bytes m 243)(Z.of_nat i)ltac:(lia))as[value Read].
 rewrite Read;cbn[mapResult checked].
 pose proof(front_input_nth m i)as Byte;unfold getD in Byte;rewrite Read in Byte.
 unfold ScanCursor.byteAt;rewrite Byte;reflexivity.
Qed.
Lemma line_skip_source m cursor:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 skipValue m whitespaceClasses cursor=W(Z.of_nat(ScanCursor.skipWs(frontInput m)(Z.to_nat(U cursor)))).
Proof. intro Size;unfold whitespaceClasses;rewrite skip_source by exact Size;reflexivity. Qed.
Lemma line_natural_next n:add(W(Z.of_nat n))(W 1)=W(Z.of_nat(n+1)).
Proof. rewrite add_word_constants;f_equal;lia. Qed.
Theorem line_source_end m inner ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->(inner<=List.length(frontInput m))%nat->
 SourceLineEnd(frontInput m)inner ending->
 LineEndCursor m(skipValue m whitespaceClasses(W(Z.of_nat inner)))(W(Z.of_nat ending)).
Proof.
 intros Size Inner End;rewrite line_skip_source by exact Size.
 rewrite word_constant_value by(rewrite line_input_length in Inner;lia);rewrite Nat2Z.id.
 set(stop:=ScanCursor.skipWs(frontInput m)inner)in *.
 assert(Stop:(stop<=List.length(frontInput m))%nat).
 { unfold stop,ScanCursor.skipWs;destruct(ScanCursor.skip_bounds Scan.isWs(frontInput m)inner)as[Low High];rewrite Nat.max_r in High by exact Inner;exact High. }
 unfold SourceLineEnd in End;fold stop in End;unfold LineEndCursor.
 rewrite input_length_word by exact Size;rewrite word_constant_value by(rewrite line_input_length in Stop;lia).
 destruct End as[[Inside[Newline Next]]|[Outside Next]].
 - left;split;[rewrite line_input_length in Inside;lia|];split.
   + rewrite line_source_byte by assumption;rewrite Newline;reflexivity.
   + rewrite Next,line_natural_next;reflexivity.
 - right;split;[rewrite line_input_length in Outside;lia|];rewrite Next;reflexivity.
Qed.
End AguaLFrontSourceLinePhysical.
Print Assumptions AguaLFrontSourceLinePhysical.line_source_end.
