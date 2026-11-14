(** Finite successful checked string-loop runs write exactly the computed
    concatenated output trace into the physical pool, preserving room and
    the exact count throughout the actual state transitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontPoolAppendFrame AguaLFrontCheckedRoom AguaLFrontStepWritten
  AguaLFrontEscapeCursor AguaLFrontEscapeGrowth AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontPoolAppendFrame AguaLFrontCheckedRoom AguaLFrontStepWritten
  AguaLFrontEscapeCursor AguaLFrontEscapeGrowth AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLoopWritten.
Local Opaque word byte U W add sub escapeStepOutput escapeCheckedStep.
Theorem escape_loop_written fuel m classes top ending index count old advanced final :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  U count=Z.of_nat(List.length old) -> PoolWritten m top old ->
  escapeCheckedLoop fuel m classes top(poolTier top)(poolIndex top)ending index count=Some(advanced,final) ->
  exists emitted,escapeLoopOutput fuel m classes top ending index count=Some emitted /\
    U advanced=Z.of_nat(List.length(old++emitted)) /\ PoolWritten final top(old++emitted).
Proof.
  revert m index count old;induction fuel as[|fuel IH];intros m index count old Top Small Room Count Written Run;[discriminate|].
  cbn[escapeCheckedLoop escapeLoopOutput]in *;destruct(U index<?U ending).
  - destruct(escapeCheckedStep m classes top(poolTier top)(poolIndex top)ending index count)as[cursor|]eqn:Step;[|discriminate].
    destruct(escape_step_written m classes top ending index count old cursor Top Small Room Count Written Step)
      as[first[First[NextCount NextWritten]]].
    destruct(escape_checked_step_room m classes top ending index count cursor Top Small Room Step)as[NextRoom Prefix].
    destruct(escape_checked_step_forget m classes top(poolTier top)(poolIndex top)ending index count cursor Step)as[Model Checked].
    pose proof(escape_step_growth m classes top(poolIndex top)ending index count cursor Model)as Frame.
    destruct(IH _ _ _ _ Top(pool_small_growth _ _ _ Frame Small)NextRoom NextCount NextWritten Run)
      as[rest[Rest[FinalCount FinalWritten]]].
    exists(first++rest);split;[rewrite First,Rest;reflexivity|rewrite app_assoc;auto].
  - injection Run as C M;subst advanced final;exists[];rewrite app_nil_r;auto.
Qed.
Print Assumptions escape_loop_written.
End AguaLFrontLoopWritten.
