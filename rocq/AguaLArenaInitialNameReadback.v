(** Every name read is absent in the constructed initial physical arena. *)
From ConLeche Require Import AguaLArenaInitialStorage AguaLArenaNameGraph AguaLArenaNameDenotation
  AguaLArenaNameStores AguaLArenaInitialNames AguaLArenaNameMemoryReadback.
Import AguaLArenaInitialStorage AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaInitialNames AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaInitialNameReadback.
Theorem initial_name_readback m : EmptyArenaStorage m -> forall fuel h,denoteMemoryName m fuel h=None.
Proof.
  intro Empty; destruct (empty_arena_names m Empty) as [Obs _].
  intros [|fuel] h; [reflexivity|].
  rewrite (name_memory_readback emptyNameGraph m Obs); cbn [denoteName]; rewrite empty_name_view; reflexivity.
Qed.
Print Assumptions initial_name_readback.
End AguaLArenaInitialNameReadback.
