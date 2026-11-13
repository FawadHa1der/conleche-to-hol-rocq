(** Explicit state of the optimized string loop.  Its model computes
    physical input decoding and real pool updates, retaining rejected cases. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeModel AguaLFrontUtf8Model AguaLFrontEscapeRun.
Import ListNotations X64Words AguaL AguaLFrontEscapeModel AguaLFrontUtf8Model AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeCursor.
Record escapeCursor := EscapeCursor { escapeIndex:word;escapeCount:word;escapeMemory:mem }.
Definition escapeTailModel m top ending index count :=
  if U index <? U ending then
    match escapeOneModel m ending index with
    | [ok;cp;next]=>if eqb ok (W 0) then None else
      match utf8PutModel m top count cp with
      | Some(advanced,after)=>if U next <=? U index then None else Some(EscapeCursor next advanced after)
      | None=>None end
    | _=>None end
  else Some(EscapeCursor index count m).
Definition escapeStepModel m classes top tier base ending index count :=
  let next:=escapeScan m classes ending index in
  let advanced:=add count (sub next index) in
  let after:=escapeRunMemory m classes tier base ending index count in
  escapeTailModel after top ending next advanced.
Fixpoint escapeLoopModel fuel m classes top tier base ending index count := match fuel with
  | O=>None
  | Datatypes.S fuel=>if U index <? U ending then
      match escapeStepModel m classes top tier base ending index count with
      | Some cursor=>escapeLoopModel fuel (escapeMemory cursor) classes top tier base ending (escapeIndex cursor) (escapeCount cursor)
      | None=>None end
    else Some(count,m)
  end.
Theorem escape_loop_model_done fuel m classes top tier base ending index count :
  (U index <? U ending)=false ->
  escapeLoopModel (Datatypes.S fuel) m classes top tier base ending index count=Some(count,m).
Proof. intro Done;cbn [escapeLoopModel];rewrite Done;reflexivity. Qed.
End AguaLFrontEscapeCursor.
