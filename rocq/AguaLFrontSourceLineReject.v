(** A failure of the unchanged source line parser forces the actual whole
    front_line routine to return its lexical rejection pair. No application
    callee outcome or successful-parse premise is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSkipCode AguaLFrontLineRecInvocation AguaLFrontSourceLineFields
 AguaLFrontSourceLineValue AguaLFrontSourceSubEnd AguaLFrontSourceLinePhysical AguaLFrontSourceLineSuccess
 AguaLFrontSourceLineFailure AguaLFrontLineRejectWhole AguaLFrontLineInvocationRun
 ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSkipCode AguaLFrontLineRecInvocation AguaLFrontSourceLineFields
 AguaLFrontSourceLineValue AguaLFrontSourceSubEnd AguaLFrontSourceLinePhysical AguaLFrontSourceLineSuccess
 AguaLFrontLineRejectWhole AguaLFrontLineInvocationRun ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineReject.
Local Opaque word byte U W B UB add skipValue lineRecValue sourceLineReaders ld8 len8.
Lemma source_byte_unsigned m i:
 U(W(Z.of_nat(ScanCursor.byteAt(frontInput m)i)))=Z.of_nat(ScanCursor.byteAt(frontInput m)i).
Proof.
 apply word_constant_value;unfold ScanCursor.byteAt;rewrite front_input_nth.
 pose proof(UB_range(getD(B 0)(AguaL.bytes m 243)(Z.of_nat i)));unfold wordModulus;lia.
Qed.
Theorem source_line_failure_rejects_actual_front_line p k declName recName exprName cursor s tag position:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+1<wordModulus->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Failure tag position->
 frontLineRun(lineRecValue sourceLineReaders)p k declName recName exprName cursor s=Ok([W 0;W 0],s).
Proof.
 intros Size Failure.
 pose proof(AguaLFrontSourceLineFailure.cases _ _ _ _ Failure)as Cases.
 set(start:=ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))in *.
 cbn beta zeta in Cases;fold start in Cases.
 destruct Cases as[Inside[NotNewline Cases]].
 assert(Start:skipValue(heap s)whitespaceClasses cursor=W(Z.of_nat start)).
 { rewrite line_skip_source by lia;reflexivity. }
 assert(StartBound:U(skipValue(heap s)whitespaceClasses cursor)<U(len8(heap s)243)).
 { rewrite Start,input_length_word by lia;rewrite word_constant_value by(rewrite line_input_length in Inside;lia).
   rewrite line_input_length in Inside;lia. }
 assert(StartRead:ld8(heap s)243(skipValue(heap s)whitespaceClasses cursor)=
   Ok(W(Z.of_nat(ScanCursor.byteAt(frontInput(heap s))start)))).
 { rewrite Start;apply line_source_byte;[lia|exact Inside]. }
 destruct Cases as[NotBrace|[Brace Cases]].
 - apply bad_open with(value:=W(Z.of_nat(ScanCursor.byteAt(frontInput(heap s))start))).
   + exact StartBound.
   + exact StartRead.
   + rewrite source_byte_unsigned;lia.
   + rewrite source_byte_unsigned;lia.
 - assert(BraceRead:ld8(heap s)243(skipValue(heap s)whitespaceClasses cursor)=Ok(W 123)).
   { rewrite StartRead,Brace;reflexivity. }
   assert(Reader:hd(W 0)(lineRecValue sourceLineReaders(heap s)(add(skipValue(heap s)whitespaceClasses cursor)(W 1)))=
     W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(start+1)%nat true 0 0 LPAbsent)))).
   { rewrite Start,line_natural_next,line_value_source by lia.
     rewrite word_constant_value by(rewrite line_input_length in Inside;lia);rewrite Nat2Z.id;reflexivity. }
   destruct Cases as[[error[offset Object]]|[value[inner[Object[Stop NotLastNewline]]]]].
   + apply zero_object;[exact StartBound|exact BraceRead|].
     rewrite Reader,Object;reflexivity.
   + destruct(line_source_success _ _ _ _ _ _ _ _ Object)as[Inner _].
     assert(Endpoint:hd(W 0)(lineRecValue sourceLineReaders(heap s)(add(skipValue(heap s)whitespaceClasses cursor)(W 1)))=W(Z.of_nat inner)).
     { rewrite Reader,Object;reflexivity. }
     assert(StopWord:skipValue(heap s)whitespaceClasses(W(Z.of_nat inner))=
       W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))inner))).
     { rewrite line_skip_source by lia;rewrite word_constant_value by(rewrite line_input_length in Inner;lia).
       rewrite Nat2Z.id;reflexivity. }
     apply trailing_object with(value:=W(Z.of_nat(ScanCursor.byteAt(frontInput(heap s))(ScanCursor.skipWs(frontInput(heap s))inner)))).
     * exact StartBound.
     * exact BraceRead.
     * rewrite Endpoint,word_constant_value by(rewrite line_input_length in Inner;lia);lia.
     * rewrite Endpoint,StopWord,input_length_word by lia.
       rewrite word_constant_value by(rewrite line_input_length in Stop;lia).
       rewrite line_input_length in Stop;lia.
     * rewrite Endpoint,StopWord;apply line_source_byte;[lia|exact Stop].
     * rewrite source_byte_unsigned;lia.
Qed.
End AguaLFrontSourceLineReject.
Print Assumptions AguaLFrontSourceLineReject.source_byte_unsigned.
Print Assumptions AguaLFrontSourceLineReject.source_line_failure_rejects_actual_front_line.
