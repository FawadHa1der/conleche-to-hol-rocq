(** Actual escape and copy bounds compose through the complete finite loop.
    The emitted count is bounded by the original input interval. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontUtf8Model AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeGrowth
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunFacts
  AguaLFrontEscapeCheckedModel AguaLFrontEscapeCount AguaLFrontSourceEscapeBounds.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontUtf8Model AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeGrowth
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunFacts
  AguaLFrontEscapeCheckedModel AguaLFrontEscapeCount AguaLFrontSourceEscapeBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLoopBounds.
Local Opaque word byte U W add sub eqb escapeOneModel utf8PutModel.
Theorem escape_tail_end m top ending index count cursor :
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  escapeTailModel m top ending index count=Some cursor -> U(escapeIndex cursor)<=U ending.
Proof.
  intros Order End;unfold escapeTailModel;destruct(U index<?U ending)eqn:Before;
    [|intro Run;injection Run as C;subst cursor;exact Order].
  destruct(escapeOneModel m ending index)as[|ok[|cp[|next rest]]]eqn:Decode;try discriminate.
  destruct rest;try discriminate;destruct(eqb ok(W 0))eqn:Valid;[discriminate|].
  destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
  destruct(U next<=?U index);[discriminate|];intro Run;injection Run as C;subst cursor.
  cbn[escapeIndex];eapply(proj2(physical_escape_bounds m ending index ok cp next End
    (proj1(Z.ltb_lt _ _)Before)Decode Valid)).
Qed.
Theorem escape_checked_step_bounds m classes top tier base ending index count cursor :
  escapeCheckedStep m classes top tier base ending index count=Some cursor ->
  U index<=U(escapeIndex cursor)<=U ending /\
  U ending<=Z.of_nat(List.length(bytes(escapeMemory cursor)243)) /\
  U(escapeCount cursor)<=U count+U(escapeIndex cursor)-U index.
Proof.
  intro Step;pose proof(escape_checked_step_count m classes top tier base ending index count cursor Step)as[Forward Count].
  destruct(escape_checked_step_forget m classes top tier base ending index count cursor Step)
    as[Model[Order[End[Dest Input]]]].
  unfold escapeStepModel in Model.
  pose proof(escape_scan_bounds m classes ending index Order)as Scan.
  assert(Bound:U(escapeIndex cursor)<=U ending).
  { eapply escape_tail_end;[exact(proj2 Scan)|rewrite escape_run_input;exact End|exact Model]. }
  pose proof(escape_tail_growth _ _ _ _ _ _ Model)as Frame.
  split;[split;assumption|split;[|exact Count]].
  rewrite(growth_bytes _ _ _ Frame 243),escape_run_input;exact End.
Qed.
Theorem escape_checked_loop_count fuel m classes top tier base ending index count advanced final :
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  escapeCheckedLoop fuel m classes top tier base ending index count=Some(advanced,final) ->
  U advanced<=U count+U ending-U index.
Proof.
  revert m index count;induction fuel as[|fuel IH];intros m index count Order End Run;[discriminate|].
  cbn[escapeCheckedLoop]in Run;destruct(U index<?U ending)eqn:Before.
  - destruct(escapeCheckedStep m classes top tier base ending index count)as[cursor|]eqn:Step;[|discriminate].
    destruct(escape_checked_step_bounds m classes top tier base ending index count cursor Step)
      as[[Lower Upper][Input Count]].
    pose proof(IH (escapeMemory cursor)(escapeIndex cursor)(escapeCount cursor)Upper Input Run);lia.
  - injection Run as Count Memory;subst advanced;apply Z.ltb_ge in Before;lia.
Qed.
Print Assumptions escape_checked_loop_count.
End AguaLFrontSourceLoopBounds.
