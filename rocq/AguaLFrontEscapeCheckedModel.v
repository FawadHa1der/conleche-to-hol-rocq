(** Executable loop model retaining the bounds established by the actual
    scan and bulk-copy commands at every iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRun
  AguaLFrontEscapeRunChecks AguaLFrontEscapeCursor.
Import X64Words AguaL AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeCheckedModel.
Definition escapeRunCheck m classes tier base ending index count :=
  (U index<=?U ending) && (U ending<=?Z.of_nat(List.length(bytes m 243))) &&
  blockBound (add base count) (sub (escapeScan m classes ending index) index)
    (words m (tierA 0 tier)) &&
  blockBound index (sub (escapeScan m classes ending index) index) (bytes m 243).
Theorem escape_run_check_spec m classes tier base ending index count :
  escapeRunCheck m classes tier base ending index count=true <->
  EscapeRunChecked m classes tier base ending index count.
Proof.
  unfold escapeRunCheck,EscapeRunChecked;repeat rewrite andb_true_iff.
  repeat rewrite Z.leb_le;tauto.
Qed.
Definition escapeCheckedStep m classes top tier base ending index count :=
  if escapeRunCheck m classes tier base ending index count then
    escapeStepModel m classes top tier base ending index count else None.
Fixpoint escapeCheckedLoop fuel m classes top tier base ending index count := match fuel with
  | O=>None
  | Datatypes.S fuel=>if U index <? U ending then
      match escapeCheckedStep m classes top tier base ending index count with
      | Some cursor=>escapeCheckedLoop fuel (escapeMemory cursor) classes top tier base ending (escapeIndex cursor) (escapeCount cursor)
      | None=>None end
    else Some(count,m)
  end.
Local Opaque word byte U W escapeStepModel.
Theorem escape_checked_step_forget m classes top tier base ending index count cursor :
  escapeCheckedStep m classes top tier base ending index count=Some cursor ->
  escapeStepModel m classes top tier base ending index count=Some cursor /\
  EscapeRunChecked m classes tier base ending index count.
Proof.
  unfold escapeCheckedStep;destruct(escapeRunCheck m classes tier base ending index count) eqn:Check;
    intro Run;[split;[exact Run|apply escape_run_check_spec;exact Check]|discriminate].
Qed.
Theorem escape_checked_loop_forget fuel m classes top tier base ending index count advanced final :
  escapeCheckedLoop fuel m classes top tier base ending index count=Some(advanced,final) ->
  escapeLoopModel fuel m classes top tier base ending index count=Some(advanced,final).
Proof.
  revert m index count;induction fuel;intros m index count Run;[discriminate|].
  cbn [escapeCheckedLoop escapeLoopModel] in *.
  destruct(U index <? U ending);[|exact Run].
  destruct(escapeCheckedStep m classes top tier base ending index count) as [cursor|] eqn:Step;
    [|discriminate].
  destruct(escape_checked_step_forget m classes top tier base ending index count cursor Step) as [Plain Check].
  rewrite Plain;apply IHfuel;exact Run.
Qed.
Print Assumptions escape_checked_loop_forget.
End AguaLFrontEscapeCheckedModel.
