(** Exact emitted trace and physical output of an entire optimized
    scan/copy/escape iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontPoolAppendFrame AguaLFrontPlainRoom AguaLFrontPlainWords AguaLFrontPlainWritten AguaLFrontTailWritten
  AguaLFrontEscapeRun AguaLFrontEscapeCursor AguaLFrontEscapeGrowth AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontPoolAppendFrame AguaLFrontPlainRoom AguaLFrontPlainWords AguaLFrontPlainWritten AguaLFrontTailWritten
  AguaLFrontEscapeRun AguaLFrontEscapeCursor AguaLFrontEscapeGrowth AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStepWritten.
Local Opaque word byte U W add sub escapeRunMemory.
Theorem escape_step_written m classes top ending index count old cursor :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  U count=Z.of_nat(List.length old) -> PoolWritten m top old ->
  escapeCheckedStep m classes top(poolTier top)(poolIndex top)ending index count=Some cursor ->
  exists emitted,escapeStepOutput m classes top ending index count=Some emitted /\
    U(escapeCount cursor)=Z.of_nat(List.length(old++emitted)) /\
    PoolWritten(escapeMemory cursor)top(old++emitted).
Proof.
  intros Top Small Room Count Written Step.
  destruct(escape_checked_step_forget m classes top(poolTier top)(poolIndex top)ending index count cursor Step)as[Model Checked].
  destruct(escape_run_room m classes top ending index count Small Room Checked)as[NextCount NextRoom].
  destruct(escape_run_written m classes top ending index count old Small Room Count Written Checked)as[PlainCount PlainWritten].
  pose proof(escape_run_growth m classes(poolTier top)(poolIndex top)ending index count)as Frame.
  unfold escapeStepModel in Model.
  destruct(escape_tail_written _ top ending _ _ _ cursor Top(pool_small_growth _ _ _ Frame Small)
    NextRoom PlainCount PlainWritten Model)as[emitted[Output[FinalCount FinalWritten]]].
  exists(escapeRunWords m classes ending index++emitted);split.
  - unfold escapeStepOutput;rewrite Output;reflexivity.
  - rewrite app_assoc;split;assumption.
Qed.
Print Assumptions escape_step_written.
End AguaLFrontStepWritten.
