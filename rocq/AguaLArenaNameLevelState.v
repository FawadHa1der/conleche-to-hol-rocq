(** The initialized shared name/level state and its preservation when an
    actual name constructor extends the name graph. Old finite level reads
    retain the same fuel and the actual heap-defined parameter-name decoder. *)
From ConLeche Require Import AguaL AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNameMemoryReadback
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelStores
  AguaLArenaInitialStorage AguaLArenaInitialLevels AguaLArenaNamedLevelExtension.
Import AguaL AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNameMemoryReadback
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelStores
  AguaLArenaInitialStorage AguaLArenaInitialLevels AguaLArenaNamedLevelExtension.
Unset Implicit Arguments.
Module AguaLArenaNameLevelState.
Record NameLevelState names levels m : Prop := {
  state_names : NameStores names m;
  state_levels : LevelStores levels m;
  state_constructed : LevelConstructed levels
}.
Definition NameLevelStep names levels target value before after := exists names',
  NameViewsExtend names names' /\ NameLevelState names' levels after /\ NameDenotes names' value target /\
  forall namesFuel levelFuel h tree,
    denoteLevel nameTree (denoteMemoryName before namesFuel) levels levelFuel h=Some tree ->
    denoteLevel nameTree (denoteMemoryName after namesFuel) levels levelFuel h=Some tree.
Theorem initial_name_level_state m : EmptyArenaStorage m -> NameLevelState emptyNameGraph emptyLevelGraph m.
Proof.
  intro Empty; destruct (empty_arena_levels m Empty) as [Names [Levels [Built Obs]]]; constructor; assumption.
Qed.
Theorem name_level_state_post names levels target value before after :
  NameLevelState names levels before -> LevelStores levels after -> NamePost names target value after ->
  NameLevelStep names levels target value before after.
Proof.
  intros [Names Levels Built] After [names' [Views [Names' Denotes]]].
  exists names'; split; [exact Views|]; split; [constructor;assumption|]; split; [exact Denotes|].
  intros namesFuel levelFuel h tree E.
  exact (named_level_memory_evaluation names names' before after levels namesFuel levelFuel h tree Names Names' Views E).
Qed.
Print Assumptions initial_name_level_state.
Print Assumptions name_level_state_post.
End AguaLArenaNameLevelState.
