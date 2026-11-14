(** A string record's stored span supplies exactly the bytes consumed by
    actual str_put_esc. No caller-supplied decoded-string witness is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
 AguaLFrontSourceStringPayload AguaLFrontSourceStringInterval AguaLFrontSourceScanStringReadout
 Scan ScanCursorResult ScanFastString.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
 AguaLFrontSourceStringPayload AguaLFrontSourceStringInterval AguaLFrontSourceScanStringReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringSpanDecoded.
Theorem string_span_decoded m first last text:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus ->StringSpan m first last text ->
 Scan.unescape(frontRemaining m last first)=Some text /\Scan.validUTF8 text=true.
Proof.
 intros Size[index[ending[First[Last Read]]]].
 destruct(ScanFastString.success_bounds _ _ _ _ Read)as[Low High].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Index:Z.to_nat(U(W(Z.of_nat index)))=index)by(rewrite word_constant_value by lia;apply Nat2Z.id).
 assert(End:U(W(Z.of_nat ending))=Z.of_nat ending)by(apply word_constant_value;lia).
 assert(Cursor:W(Z.of_nat ending)=sourceScanString m(W(Z.of_nat index))).
 { unfold sourceScanString;rewrite Index,Read;reflexivity. }
 assert(Nonzero:W(Z.of_nat ending)<>W 0).
 { intro Equal;pose proof(f_equal U Equal)as Same;rewrite End in Same;change(U(W 0))with 0 in Same;lia. }
 destruct(source_string_interval m(W(Z.of_nat index))(W(Z.of_nat ending))Size Cursor Nonzero)
  as[output[Parsed[Decoded[Valid Bounds]]]].
 rewrite Index,End,Nat2Z.id in Parsed.
 pose proof(ScanFastString.refines(frontInput m)index)as Source;rewrite Read in Source;cbn[ScanCursorResult.erase]in Source.
 rewrite <-Source in Parsed;injection Parsed as Same;subst output.
 rewrite First,Last;auto.
Qed.
End AguaLFrontSourceStringSpanDecoded.
Print Assumptions AguaLFrontSourceStringSpanDecoded.string_span_decoded.
