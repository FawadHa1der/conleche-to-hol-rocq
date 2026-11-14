(** Exact source unescape equation for one complete optimized physical
    iteration: maximal plain copy followed by its reached escape decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontInputSlice AguaLFrontPlainBoundary
  AguaLFrontPlainScan AguaLFrontPlainWords AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeRunChecks
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourcePlainRun AguaLFrontSourcePlainSuffix
  AguaLFrontSourceTailOutput Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontInputSlice AguaLFrontPlainBoundary
  AguaLFrontPlainScan AguaLFrontPlainWords AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeRunChecks
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourcePlainRun AguaLFrontSourcePlainSuffix AguaLFrontSourceTailOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStepOutput.
Local Opaque word byte U W add sub escapeRunMemory escapeScan.
Lemma plain_output_words m ending index : U index<=U ending ->
  outputNaturals(escapeRunWords m escapeClasses ending index)=plainOutput m ending index.
Proof.
  intro Order;rewrite plain_words_natural by exact Order;rewrite front_remaining_slice,firstn_map;reflexivity.
Qed.
Theorem source_step_output m top ending index count cursor :
  escapeCheckedStep m escapeClasses top(poolTier top)(poolIndex top)ending index count=Some cursor ->
  exists emitted,escapeStepOutput m escapeClasses top ending index count=Some emitted /\
    Scan.unescape(frontRemaining m ending index)=
      option_map(app(outputNaturals emitted))
        (Scan.unescape(frontRemaining(escapeMemory cursor)ending(escapeIndex cursor))).
Proof.
  intro Step;destruct(escape_checked_step_forget m escapeClasses top(poolTier top)(poolIndex top)ending index count cursor Step)
    as[Model[Order[End[Dest Input]]]].
  unfold escapeStepModel in Model.
  destruct(source_tail_output
    (escapeRunMemory m escapeClasses(poolTier top)(poolIndex top)ending index count)
    top ending(escapeScan m escapeClasses ending index)
    (add count(sub(escapeScan m escapeClasses ending index)index))cursor)as[tail[Tail Source]].
  - intro Before;rewrite(front_remaining_bytes _ m ending _
      (escape_run_input m escapeClasses(poolTier top)(poolIndex top)ending index count)).
    apply plain_scan_backslash;assumption.
  - exact Model.
  - exists(escapeRunWords m escapeClasses ending index++tail);split.
    + unfold escapeStepOutput;rewrite Tail;reflexivity.
    + rewrite(source_plain_copy m(poolTier top)(poolIndex top)ending index count Order),Source.
      unfold outputNaturals at 2;rewrite map_app;change(map(fun value=>Z.to_nat(U value))(escapeRunWords m escapeClasses ending index))
        with(outputNaturals(escapeRunWords m escapeClasses ending index));rewrite plain_output_words by exact Order.
      destruct(Scan.unescape(frontRemaining(escapeMemory cursor)ending(escapeIndex cursor)));cbn[option_map];
        [rewrite app_assoc;reflexivity|reflexivity].
Qed.
Print Assumptions source_step_output.
End AguaLFrontSourceStepOutput.
