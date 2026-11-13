(** The optimized run really advances within the supplied input interval;
    its byte count cannot wrap, and its writes leave the input unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLScanSource AguaLHeapUpdateDomains
  AguaLArenaHandleBitOps AguaLFrontEscapeRun.
Import ListNotations X64Words AguaL AguaLScanSource AguaLHeapUpdateDomains AguaLArenaHandleBitOps AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeRunFacts.
Local Opaque word byte U W add sub scanN.
Theorem escape_scan_unsigned m classes ending index : U index<=U ending ->
  U(escapeScan m classes ending index)=scanN(bytes m 243) classes (U index) (U ending).
Proof.
  intro Ordered;unfold escapeScan;apply word_constant_value.
  pose proof(@scanN_bounds (bytes m 243) classes (U index) (U ending) Ordered) as Bounds.
  pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Theorem escape_scan_bounds m classes ending index : U index<=U ending ->
  U index<=U(escapeScan m classes ending index)<=U ending.
Proof. intro Ordered;rewrite(escape_scan_unsigned m classes ending index Ordered);apply scanN_bounds;exact Ordered. Qed.
Theorem escape_run_count m classes ending index : U index<=U ending ->
  U(sub (escapeScan m classes ending index) index)=U(escapeScan m classes ending index)-U index.
Proof.
  intro Ordered;rewrite sub_unsigned;apply Z.mod_small.
  pose proof(escape_scan_bounds m classes ending index Ordered);pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Theorem escape_run_update m classes tier base ending index count :
  WordHeapUpdate m (escapeRunMemory m classes tier base ending index count) (tierA 0 tier).
Proof. unfold escapeRunMemory;apply copy8w_heap_update. Qed.
Theorem escape_run_input m classes tier base ending index count :
  bytes(escapeRunMemory m classes tier base ending index count) 243=bytes m 243.
Proof. exact(word_update_bytes (escape_run_update m classes tier base ending index count) 243). Qed.
Print Assumptions escape_run_count.
Print Assumptions escape_run_input.
End AguaLFrontEscapeRunFacts.
