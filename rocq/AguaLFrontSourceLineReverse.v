(** Reverse the computed object-parser endpoint and physical line ending.
    The returned natural cursor is constructed; word injectivity is used
    only at cursors already bounded by the physical input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode
 AguaLFrontLineRecInvocation AguaLFrontSourceLineFields AguaLFrontSourceLineValue
 AguaLFrontSourceSubEnd AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical
 AguaLFrontLineObjectRun AguaLArenaHandleBitOps AguaLFrontHasEscapeSlice Scan ScanCursor ScanTypes ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode
 AguaLFrontLineRecInvocation AguaLFrontSourceLineFields AguaLFrontSourceLineValue
 AguaLFrontSourceSubEnd AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical
 AguaLFrontLineObjectRun AguaLArenaHandleBitOps AguaLFrontHasEscapeSlice ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineReverse.
Local Opaque word byte U W sourceLineReaders lineRecValue skipValue ld8 len8.
Theorem object_success m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 hd(W 0)(lineRecValue sourceLineReaders m index)<>W 0->
 exists value ending,ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent=Success value ending.
Proof.
 intros Size Nonzero;pose proof(line_value_source m index Size)as End.
 destruct(ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent)as[value ending|tag position]eqn:Parsed.
 - exists value,ending;reflexivity.
 - cbn[readerEnd]in End;contradiction.
Qed.
Theorem ending_source m inner ending:
 Z.of_nat(List.length(AguaL.bytes m 243))+1<wordModulus->
 (inner<=List.length(frontInput m))%nat->
 LineEndCursor m(skipValue m whitespaceClasses(W(Z.of_nat inner)))ending->
 exists next,SourceLineEnd(frontInput m)inner next/\ending=W(Z.of_nat next).
Proof.
 intros Size Inner End.
 rewrite line_skip_source in End by lia.
 rewrite word_constant_value in End by(rewrite line_input_length in Inner;lia).
 rewrite Nat2Z.id in End.
 set(stop:=ScanCursor.skipWs(frontInput m)inner)in *.
 assert(Stop:(stop<=List.length(frontInput m))%nat).
 { unfold stop,ScanCursor.skipWs;destruct(ScanCursor.skip_bounds Scan.isWs(frontInput m)inner)as[Low High];rewrite Nat.max_r in High by exact Inner;exact High. }
 unfold LineEndCursor in End.
 rewrite input_length_word in End by lia.
 rewrite word_constant_value in End by(rewrite line_input_length in Stop;lia).
 destruct End as[[Inside[Read Next]]|[Outside Next]].
 - assert(Bound:(stop<List.length(frontInput m))%nat)by(rewrite line_input_length;lia).
   rewrite line_source_byte in Read by lia.
   assert(Bytes:U(W(Z.of_nat(ScanCursor.byteAt(frontInput m)stop)))=U(W 10))by(apply(f_equal(fun o=>match o with Ok w=>U w|_=>0 end))in Read;exact Read).
   assert(ByteBound:0<=Z.of_nat(ScanCursor.byteAt(frontInput m)stop)<wordModulus).
   { unfold ScanCursor.byteAt;rewrite front_input_nth;pose proof(UB_range(getD(B 0)(AguaL.bytes m 243)(Z.of_nat stop)));unfold wordModulus;lia. }
   rewrite word_constant_value in Bytes by exact ByteBound.
   change(U(W 10))with 10 in Bytes.
   exists(stop+1)%nat;split.
   + left;fold stop;split;[exact Bound|split;[lia|reflexivity]].
   + rewrite Next,line_natural_next;reflexivity.
 - exists 0%nat;split;[right;fold stop;split;[rewrite line_input_length;lia|reflexivity]|exact Next].
Qed.
Theorem source_line_construct input cursor value inner ending:
 (ScanCursor.skipWs input cursor<List.length input)%nat->
 ScanCursor.byteAt input(ScanCursor.skipWs input cursor)=123%nat->
 ScanFastLineLoop.scanLineLoop input(ScanCursor.skipWs input cursor+1)%nat true 0 0 LPAbsent=Success value inner->
 SourceLineEnd input inner ending->
 ScanFastLineNatural.scanLineFwd input cursor=Success value ending.
Proof.
 intros Inside Brace Parsed End;unfold ScanFastLineNatural.scanLineFwd.
 rewrite Brace;cbn[Nat.eqb negb].
 assert(Before:(List.length input<=?ScanCursor.skipWs input cursor)%nat=false)by(apply Nat.leb_gt;exact Inside).
 rewrite Before,Parsed.
 unfold SourceLineEnd in End;destruct End as[[Stop[Newline Next]]|[Stop Next]].
 - rewrite Newline;cbn[Nat.eqb];rewrite Next;reflexivity.
 - assert(Sentinel:ScanCursor.byteAt input(ScanCursor.skipWs input inner)=0%nat).
   { unfold ScanCursor.byteAt;apply nth_overflow;exact Stop. }
   rewrite Sentinel;cbn[Nat.eqb].
   assert(Done:(List.length input<=?ScanCursor.skipWs input inner)%nat=true)by(apply Nat.leb_le;exact Stop).
   rewrite Done,Next;reflexivity.
Qed.
End AguaLFrontSourceLineReverse.
Print Assumptions AguaLFrontSourceLineReverse.object_success.
Print Assumptions AguaLFrontSourceLineReverse.ending_source.
Print Assumptions AguaLFrontSourceLineReverse.source_line_construct.
