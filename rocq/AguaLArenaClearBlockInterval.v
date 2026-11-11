(** The independent upper-half memory model zeros exactly its interval,
    using the already proved concrete eight-store loop effect. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval AguaLArenaGrowClearModel.
Import X64Words AguaL AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval AguaLArenaGrowClearModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaClearBlockInterval.
Theorem zero_blocks_effect sa tier cursor fuel m : U cursor+8*Z.of_nat fuel<wordModulus ->
  U cursor+8*Z.of_nat fuel<=Z.of_nat (List.length (words m (tierA sa tier))) ->
  ZeroRange (tierA sa tier) m (zeroBlocks sa tier cursor fuel m) (U cursor) (U cursor+8*Z.of_nat fuel).
Proof.
  intros Wrap Room.
  pose proof (zero_iterations_effect sa fuel
    (State m (fun j=>match j with O=>tier | 7%nat=>cursor | _=>W 0 end)) Wrap Room) as Effect.
  rewrite zero_iterations_memory in Effect; exact Effect.
Qed.
Print Assumptions zero_blocks_effect.
End AguaLArenaClearBlockInterval.
