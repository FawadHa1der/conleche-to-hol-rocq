(** Exact physical has_escape result versus the pinned source scanner's
    indexed escape predicate, including empty and truncated input slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution AguaLFrontHasEscapeSlice ScanCursorEscape.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice AguaLFrontEscapeLoopCode
  AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution AguaLFrontHasEscapeSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHasEscape.
Theorem has_escape_source m index ending : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  hasEscapeValue m escapeClasses index ending=
    if ScanCursorEscape.hasEscape(frontInput m)(Z.to_nat(U index))(Z.to_nat(U ending))then W 1 else W 0.
Proof.
  intro Size;rewrite has_escape_slice by exact Size;rewrite ScanCursorEscape.hasEscape_slice.
  unfold frontRemaining;rewrite skipn_firstn_comm;reflexivity.
Qed.
Theorem has_escape_source_invoke p fuel name state index ending values final :
  lookup p name=Some(exactHasEscape escapeClasses) ->
  Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[if ScanCursorEscape.hasEscape(frontInput(heap state))(Z.to_nat(U index))(Z.to_nat(U ending))then W 1 else W 0] /\
  final=state.
Proof.
  intros Lookup Size Run;destruct(has_escape_invoke p fuel escapeClasses name state index ending values final Lookup Run)
    as[Values Final];rewrite has_escape_source in Values by exact Size;auto.
Qed.
Print Assumptions has_escape_source_invoke.
End AguaLFrontSourceHasEscape.
