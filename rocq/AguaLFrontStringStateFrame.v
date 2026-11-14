(** The complete shared name/level interpretation survives actual escaped
    string allocation, with live string-record ranges retained for the next append. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded
  AguaLArenaNameLevelState AguaLFrontStringWriteFrame AguaLFrontStringNameFrame AguaLFrontStringLevelFrame
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontStrPutPool AguaLFrontStrPutAllocation.
Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded
  AguaLArenaNameLevelState AguaLFrontStringWriteFrame AguaLFrontStringNameFrame AguaLFrontStringLevelFrame
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontStrPutPool AguaLFrontStrPutAllocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringStateFrame.
Theorem string_shared_state_frame names levels m final :
  StringWriteFrame m final -> PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m ->
  NameLevelState names levels m -> NameLevelState names levels final.
Proof.
  intros Frame Prefix Bounds [Names Levels Built];constructor.
  - eapply string_name_stores;eassumption.
  - eapply string_level_stores;eassumption.
  - exact Built.
Qed.
Theorem str_put_shared_state names levels p fuel classes name escapeName utf8Name state start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  invoke p(exec p fuel)name(start::ending::nil)state=Ok(values,final) ->
  NameLevelState names levels(heap final) /\ NamePoolBounded(heap final).
Proof.
  intros Lookup Read Write OK Bounds State Run.
  destruct(str_put_allocation p fuel classes name escapeName utf8Name state start ending values final
    Lookup Read Write OK Run)as[count[Values[Frame[Top[Unsigned Room]]]]].
  pose proof(str_put_pool_prefix p fuel classes name escapeName utf8Name state start ending values final
    Lookup Read Write OK Run)as Prefix.
  split;[eapply string_shared_state_frame;eassumption|].
  apply string_write_pool_bounded with(m:=heap state);try assumption;rewrite Unsigned;pose proof(U_range count);lia.
Qed.
Print Assumptions str_put_shared_state.
End AguaLFrontStringStateFrame.
