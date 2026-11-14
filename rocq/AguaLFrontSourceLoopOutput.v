(** A complete successful real checked string loop emits precisely
    Scan.unescape of its bounded remaining input.  This identifies the
    physical trace with the source computation, not an assumed decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontInputSlice AguaLFrontInputSliceRead
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourceStepOutput AguaLFrontSourceLoopBounds Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontInputSlice AguaLFrontInputSliceRead
  AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourceStepOutput AguaLFrontSourceLoopBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLoopOutput.
Local Opaque word byte U W add sub escapeCheckedStep escapeStepOutput.
Theorem source_loop_output fuel m top ending index count advanced final :
  U index<=U ending ->
  escapeCheckedLoop fuel m escapeClasses top(poolTier top)(poolIndex top)ending index count=Some(advanced,final) ->
  exists emitted,escapeLoopOutput fuel m escapeClasses top ending index count=Some emitted /\
    Scan.unescape(frontRemaining m ending index)=Some(outputNaturals emitted).
Proof.
  revert m index count;induction fuel as[|fuel IH];intros m index count Order Run;[discriminate|].
  cbn[escapeCheckedLoop escapeLoopOutput]in *;destruct(U index<?U ending)eqn:Before.
  - destruct(escapeCheckedStep m escapeClasses top(poolTier top)(poolIndex top)ending index count)as[cursor|]eqn:Step;[|discriminate].
    destruct(source_step_output m top ending index count cursor Step)as[first[First Source]].
    destruct(escape_checked_step_bounds m escapeClasses top(poolTier top)(poolIndex top)ending index count cursor Step)
      as[[Lower Upper]Rest].
    destruct(IH _ _ _ Upper Run)as[rest[Trace Result]].
    exists(first++rest);split;[rewrite First,Trace;reflexivity|].
    rewrite Source,Result;unfold outputNaturals;rewrite map_app;reflexivity.
  - apply Z.ltb_ge in Before;assert(Index:index=ending)by(apply U_injective;lia);subst index.
    exists[];split;[reflexivity|rewrite front_remaining_done;reflexivity].
Qed.
Print Assumptions source_loop_output.
End AguaLFrontSourceLoopOutput.
