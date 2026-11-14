(** Physical output counts cannot increase faster than the successful
    input cursor.  This estimate does not assume that count addition fits. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps
  AguaLFrontUtf8Model AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeProgressSize
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunFacts AguaLFrontEscapeCheckedModel.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontUtf8Model
  AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeProgressSize
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunFacts AguaLFrontEscapeCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeCount.
Local Opaque word byte U W add sub eqb escapeOneModel.
Lemma utf8_put_count m top count cp advanced final :
  utf8PutModel m top count cp=Some(advanced,final) ->
  U advanced<=U count+Z.of_nat(List.length(utf8Words cp)).
Proof.
  unfold utf8PutModel;destruct(_<=?_);intro Run;[discriminate|].
  injection Run as Count Memory;subst advanced.
  rewrite add_unsigned,(word_constant_value (Z.of_nat(List.length(utf8Words cp))))
    by(pose proof(utf8_words_length cp);unfold wordModulus;lia).
  apply Z.mod_le;[pose proof(U_range count);lia|unfold wordModulus;lia].
Qed.
Theorem escape_tail_count m top ending index count cursor :
  escapeTailModel m top ending index count=Some cursor ->
  U index<=U(escapeIndex cursor) /\
  U(escapeCount cursor)<=U count+U(escapeIndex cursor)-U index.
Proof.
  unfold escapeTailModel;destruct(U index<?U ending)eqn:Before;[|intro Run;injection Run as C;subst cursor;cbn;lia].
  destruct(escapeOneModel m ending index)as[|ok[|cp[|next rest]]]eqn:Decode;try discriminate.
  destruct rest;try discriminate.
  destruct(eqb ok(W 0))eqn:Valid;[discriminate|].
  destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
  destruct(U next<=?U index)eqn:Advance;[discriminate|].
  intro Run;injection Run as C;subst cursor;cbn[escapeIndex escapeCount].
  apply Z.leb_gt in Advance.
  pose proof(escape_one_progress_size m ending index ok cp next Decode Valid Advance)as[Size Width].
  pose proof(utf8_put_count m top count cp advanced final Write);split;lia.
Qed.
Theorem escape_checked_step_count m classes top tier base ending index count cursor :
  escapeCheckedStep m classes top tier base ending index count=Some cursor ->
  U index<=U(escapeIndex cursor) /\
  U(escapeCount cursor)<=U count+U(escapeIndex cursor)-U index.
Proof.
  intro Step;destruct(escape_checked_step_forget m classes top tier base ending index count cursor Step)
    as[Model[Order[End[Dest Input]]]].
  unfold escapeStepModel in Model;apply escape_tail_count in Model;destruct Model as[Forward Count].
  assert(Added:U(add count(sub(escapeScan m classes ending index)index))<=
    U count+U(sub(escapeScan m classes ending index)index)).
  { rewrite add_unsigned;apply Z.mod_le;[pose proof(U_range count);pose proof(U_range(sub(escapeScan m classes ending index)index));lia|unfold wordModulus;lia]. }
  rewrite escape_run_count in Added by exact Order.
  pose proof(escape_scan_bounds m classes ending index Order);split;lia.
Qed.
Print Assumptions escape_checked_step_count.
End AguaLFrontEscapeCount.
