(** Selected-tier room and the old physical pool prefix are preserved
    by every iteration and finite successful run of the actual checked
    string loop.  No scanner interpretation or future-span bound is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontPlainRoom AguaLFrontTailRoom
  AguaLFrontEscapeRun AguaLFrontEscapeGrowth AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel.
Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontPlainRoom AguaLFrontTailRoom
  AguaLFrontEscapeRun AguaLFrontEscapeGrowth AguaLFrontEscapeCursor AguaLFrontEscapeCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontCheckedRoom.
Local Opaque word byte U W add sub escapeRunMemory.
Theorem escape_checked_step_room m classes top ending index count cursor :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  escapeCheckedStep m classes top(poolTier top)(poolIndex top)ending index count=Some cursor ->
  PoolRoom(escapeMemory cursor)top(escapeCount cursor) /\
  PoolPrefixAgree m(escapeMemory cursor)top.
Proof.
  intros Top Small Room Step.
  destruct(escape_checked_step_forget m classes top(poolTier top)(poolIndex top)ending index count cursor Step)
    as[Model Checked].
  destruct(escape_run_room m classes top ending index count Small Room Checked)as[Count NextRoom].
  pose proof(escape_run_growth m classes(poolTier top)(poolIndex top)ending index count)as Frame.
  pose proof(pool_small_growth _ _ _ Frame Small)as NextSmall.
  unfold escapeStepModel in Model.
  destruct(escape_tail_room _ top ending _ _ cursor Top NextSmall NextRoom Model)as[Result Prefix].
  split;[exact Result|eapply pool_prefix_transitive;[|exact Prefix]].
  apply escape_run_pool_prefix;[exact Top|exact Small|apply(pool_room_small m top count Small Room)|exact Checked].
Qed.
Theorem escape_checked_loop_room fuel m classes top ending index count advanced final :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  escapeCheckedLoop fuel m classes top(poolTier top)(poolIndex top)ending index count=Some(advanced,final) ->
  PoolRoom final top advanced /\ PoolPrefixAgree m final top.
Proof.
  revert m index count;induction fuel as[|fuel IH];intros m index count Top Small Room Run;[discriminate|].
  cbn[escapeCheckedLoop]in Run;destruct(U index<?U ending).
  - destruct(escapeCheckedStep m classes top(poolTier top)(poolIndex top)ending index count)as[cursor|]eqn:Step;[|discriminate].
    destruct(escape_checked_step_room m classes top ending index count cursor Top Small Room Step)as[NextRoom Prefix].
    destruct(escape_checked_step_forget m classes top(poolTier top)(poolIndex top)ending index count cursor Step)as[Model Checked].
    pose proof(escape_step_growth m classes top(poolIndex top)ending index count cursor Model)as Frame.
    destruct(IH _ _ _ Top (pool_small_growth _ _ _ Frame Small) NextRoom Run)as[Result Rest].
    split;[exact Result|eapply pool_prefix_transitive;eassumption].
  - injection Run as Count Memory;subst final advanced;split;[exact Room|apply pool_prefix_reflexive].
Qed.
Print Assumptions escape_checked_loop_room.
End AguaLFrontCheckedRoom.
