(** Store observations and graph equations suffice for the worker's
    read-only constructor frame in both arena modes. *)
From ConLeche Require Import AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant.
Import AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant.
Unset Implicit Arguments.
Module AguaLInvariantFrames.

Theorem invariant_read_frame names levels m mf :
  (forall c,StoreReadFrame (constructorSchema c) m mf) ->
  words mf (Tiered 0 false)=words m (Tiered 0 false) ->
  words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  (forall t,words mf (tierA 55 t)=words m (tierA 55 t)) ->
  (forall t,words mf (tierA 56 t)=words m (tierA 56 t)) ->
  (forall t,words mf (tierA 57 t)=words m (tierA 57 t)) ->
  NameLevelInvariant names levels m -> NameLevelInvariant names levels mf.
Proof.
  intros Frames Low High Succ Max IMax [Names Levels Graph]; constructor.
  - eapply (name_stores_read_frame names m mf); [apply Frames|apply Frames|apply Frames|exact Low|exact High|exact Names].
  - eapply (level_stores_read_frame levels m mf); eassumption.
  - exact Graph.
Qed.

End AguaLInvariantFrames.
Print Assumptions AguaLInvariantFrames.invariant_read_frame.
