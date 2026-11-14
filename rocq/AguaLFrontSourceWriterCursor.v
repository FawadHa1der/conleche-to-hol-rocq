(** The input-to-output size invariant is preserved by actual checked
    iterations and supplies every reached UTF-8 emitter cursor condition. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontUtf8Model
  AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor AguaLFrontEscapeModel AguaLFrontEscapeCursor
  AguaLFrontEscapeCheckedModel AguaLFrontEscapeCount AguaLFrontEscapeProgressSize
  AguaLFrontSourceEscapeBounds AguaLFrontSourceLoopBounds.
Import X64Words AguaL AguaLArenaPool AguaLFrontUtf8Model AguaLFrontUtf8ReadResult
  AguaLFrontUtf8PoolCursor AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel
  AguaLFrontEscapeCount AguaLFrontEscapeProgressSize AguaLFrontSourceEscapeBounds AguaLFrontSourceLoopBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceWriterCursor.
Definition StringCountBound start index count:=U count<=U index-U start.
Local Opaque word byte U W add sub eqb.
Theorem escape_iteration_count_invariant m classes top tier base start ending index count cursor :
  StringCountBound start index count ->
  escapeCheckedStep m classes top tier base ending index count=Some cursor ->
  StringCountBound start(escapeIndex cursor)(escapeCount cursor).
Proof.
  intros Bound Step;pose proof(escape_checked_step_count m classes top tier base ending index count cursor Step).
  unfold StringCountBound in *;lia.
Qed.
Theorem reached_utf8_cursor m top start ending index count ok cp next :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U index<U ending ->
  StringCountBound start index count ->
  U(poolIndex top)+U ending-U start<1099511627776 ->
  escapeOneModel m ending index=(ok::cp::next::nil) -> eqb ok(W 0)=false ->
  Utf8CursorFits top count cp.
Proof.
  intros End Before Count Capacity Decode Valid.
  pose proof(physical_escape_bounds m ending index ok cp next End Before Decode Valid)as[Progress Upper].
  pose proof(escape_one_progress_size m ending index ok cp next Decode Valid ltac:(lia))as[Size Consumed].
  apply utf8_pool_cursor_fits;unfold StringCountBound in Count;lia.
Qed.
Print Assumptions reached_utf8_cursor.
End AguaLFrontSourceWriterCursor.
