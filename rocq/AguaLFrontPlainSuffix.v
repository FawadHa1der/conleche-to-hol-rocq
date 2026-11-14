(** The actual scan cursor selects exactly the suffix following the
    maximal bounded plain prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Import X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan AguaLFrontEscapeLoopCode
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainSuffix.
Local Opaque word byte U W add sub scanN.
Theorem plain_scan_index m ending index : U index<=U ending ->
  Z.to_nat(U(escapeScan m escapeClasses ending index))=
    (Z.to_nat(U index)+plainCount(frontSlice m ending index))%nat.
Proof.
  intro Order;pose proof(escape_plain_count m ending index Order)as Count.
  rewrite escape_run_count in Count by exact Order.
  change(U(escapeScan m escapeClasses ending index)-U index=
    Z.of_nat(plainCount(frontSlice m ending index)))in Count.
  pose proof(U_range index);pose proof(U_range(escapeScan m escapeClasses ending index));lia.
Qed.
Theorem front_remaining_after_plain m ending index : U index<=U ending ->
  frontRemaining m ending(escapeScan m escapeClasses ending index)=
    skipn(plainCount(frontSlice m ending index))(frontRemaining m ending index).
Proof.
  intro Order;unfold frontRemaining;rewrite plain_scan_index by exact Order.
  rewrite skipn_skipn;f_equal;lia.
Qed.
Print Assumptions front_remaining_after_plain.
End AguaLFrontPlainSuffix.
