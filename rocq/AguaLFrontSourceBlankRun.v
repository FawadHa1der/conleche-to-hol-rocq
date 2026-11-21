(** Direct source blank parsing determines both actual empty-line branches,
    including trailing whitespace at end of file. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSkipCode AguaLFrontLineInvocationRun AguaLFrontSourceLinePhysical AguaLFrontSourceBlank AguaLFrontBlankRun
 Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSkipCode AguaLFrontLineInvocationRun AguaLFrontSourceLinePhysical AguaLFrontSourceBlank AguaLFrontBlankRun ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBlankRun.
Local Opaque U W add.
Theorem front_line_source_blank readLine p k declName recName exprName cursor s ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success LRBlank ending->
 frontLineRun readLine p k declName recName exprName cursor s=Ok([W 1;W(Z.of_nat ending)],s).
Proof.
 intros Size Parsed;pose proof(source_line_blank _ _ _ Parsed)as End.
 unfold SourceBlankEnd in End;set(start:=ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))in *.
 pose proof(ScanCursor.skip_bounds Scan.isWs(frontInput(heap s))(Z.to_nat(U cursor)))as[Low High].
 change(start<=Nat.max(Z.to_nat(U cursor))(List.length(frontInput(heap s))))%nat in High.
 assert(Cursor:(Z.of_nat(Z.to_nat(U cursor))<wordModulus))by(rewrite Z2Nat.id by(apply U_range);apply U_range).
 assert(StartBound:Z.of_nat start<wordModulus).
 { rewrite line_input_length in High;destruct(Nat.max_spec(Z.to_nat(U cursor))(List.length(AguaL.bytes(heap s)243)))as[[Order Equal]|[Order Equal]];rewrite Equal in High;lia. }
 eapply(front_line_blank_run readLine p k declName recName exprName cursor s(W(Z.of_nat start))).
 - apply line_skip_source;exact Size.
 - rewrite word_constant_value by lia;rewrite input_length_word by exact Size.
   destruct End as[[Inside[Newline Last]]|[Outside Last]].
   + left;split;[rewrite line_input_length in Inside;lia|];split.
     * rewrite line_source_byte by assumption;rewrite Newline;reflexivity.
     * rewrite Last,line_natural_next;reflexivity.
   + right;split;[rewrite line_input_length in Outside;lia|];rewrite Last;reflexivity.
Qed.
End AguaLFrontSourceBlankRun.
Print Assumptions AguaLFrontSourceBlankRun.front_line_source_blank.
