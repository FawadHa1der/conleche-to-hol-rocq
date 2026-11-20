(** Whole direct source object parsing determines the actual front_line
    application path and next cursor. Artifact parser facts discharge the
    generic value contract; no successful interpreter call is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontLineObjectRun AguaLFrontSourceLineForward
 AguaLFrontSourceLinePhysical AguaLFrontSourceSubEnd ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontLineObjectRun AguaLFrontSourceLineForward
 AguaLFrontSourceLinePhysical AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineObject.
Local Opaque word byte U W add frontLineRun frontLineReturn frontLineSelected.
Theorem front_line_source_object readLine p k declName recName exprName cursor s value ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (forall index,List.length(readLine(heap s)index)=6%nat/\hd(W 0)(readLine(heap s)index)=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent))))->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success value ending->value<>LRBlank->
 let start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor))))in
 frontLineRun readLine p k declName recName exprName cursor s=
 frontLineReturn(W(Z.of_nat ending))
 (frontLineSelected p k declName recName exprName start(readLine(heap s)(add start(W 1)))s).
Proof.
 intros Size Reads Parsed Nonblank;cbn zeta.
 destruct(line_forward_source _ _ _ _ Parsed Nonblank)as[Inside[Brace[inner[Object[Bounds End]]]]].
 set(start:=ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))in *.
 pose proof(line_input_length(heap s))as Length.
 assert(StartBound:Z.of_nat start<wordModulus)by lia.
 assert(InnerBound:Z.of_nat inner<wordModulus)by lia.
 assert(Entry:Z.to_nat(U(add(W(Z.of_nat start))(W 1)))=(start+1)%nat).
 { rewrite line_natural_next,word_constant_value by lia;apply Nat2Z.id. }
 destruct(Reads(add(W(Z.of_nat start))(W 1)))as[Count Endpoint];rewrite Entry,Object in Endpoint;cbn[readerEnd]in Endpoint.
 eapply front_line_object_run with
 (stop:=AguaLFrontSkipCode.AguaLFrontSkipCode.skipValue(heap s)AguaLFrontSkipCode.AguaLFrontSkipCode.whitespaceClasses(W(Z.of_nat inner))).
 - apply line_skip_source;exact Size.
 - rewrite word_constant_value by lia;rewrite input_length_word by exact Size;lia.
 - rewrite line_source_byte by assumption;rewrite Brace;reflexivity.
 - reflexivity.
 - exact Count.
 - rewrite Endpoint,word_constant_value by lia;lia.
 - rewrite Endpoint;reflexivity.
 - apply line_source_end;[exact Size|lia|exact End].
Qed.
End AguaLFrontSourceLineObject.
Print Assumptions AguaLFrontSourceLineObject.front_line_source_object.
