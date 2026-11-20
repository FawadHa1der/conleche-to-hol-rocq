(** Actual string and hints model values satisfy their direct source reader
    contracts. The invocation layer separately retains its string +4 guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHintsCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceHints AguaLFrontSourceHintsBounds AguaLFrontSourceObjectListState
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorHints ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHintsCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceHints AguaLFrontSourceHintsBounds AguaLFrontSourceObjectListState
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceTextHintReaders.
Local Opaque word byte U W.
Theorem string_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource Bytes m sourceScanString ScanFastString.scanString.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split.
 - unfold sourceScanString;rewrite word_constant_value by lia;rewrite Nat2Z.id.
   unfold stringReadout,readerEnd;destruct(ScanFastString.scanString(frontInput m)i);reflexivity.
 - exact(sub_end_bound(frontInput m)0 kStr i).
Qed.
Theorem hints_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource HintsRec m hintsValue ScanCursorHints.scanHints.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite hints_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|apply hints_endpoint_bound].
Qed.
End AguaLFrontSourceTextHintReaders.
Print Assumptions AguaLFrontSourceTextHintReaders.string_reader_source.
Print Assumptions AguaLFrontSourceTextHintReaders.hints_reader_source.
