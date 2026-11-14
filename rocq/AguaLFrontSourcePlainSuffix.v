(** Source unescaping factors at the actual scan cursor, including the
    memory state after the real plain-run copy. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan AguaLFrontPlainSuffix
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontSourcePlainRun Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan AguaLFrontPlainSuffix
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontSourcePlainRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePlainSuffix.
Definition plainOutput m ending index:=byteNaturals(firstn(plainCount(frontSlice m ending index))(frontSlice m ending index)).
Theorem source_plain_scan m ending index : U index<=U ending ->
  Scan.unescape(frontRemaining m ending index)=
    option_map(app(plainOutput m ending index))
      (Scan.unescape(frontRemaining m ending(escapeScan m escapeClasses ending index))).
Proof.
  intro Order;rewrite front_remaining_after_plain by exact Order.
  rewrite !front_remaining_slice,skipn_map;unfold plainOutput.
  exact(source_plain_run(frontSlice m ending index)).
Qed.
Theorem source_plain_copy m tier base ending index count : U index<=U ending ->
  Scan.unescape(frontRemaining m ending index)=
    option_map(app(plainOutput m ending index))
      (Scan.unescape(frontRemaining(escapeRunMemory m escapeClasses tier base ending index count)
        ending(escapeScan m escapeClasses ending index))).
Proof.
  intro Order;rewrite(front_remaining_bytes _ m ending _ (escape_run_input m escapeClasses tier base ending index count)).
  apply source_plain_scan;exact Order.
Qed.
Print Assumptions source_plain_copy.
End AguaLFrontSourcePlainSuffix.
