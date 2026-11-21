(** Pure recursor parser limits remain attached to the block's ordered source
    records while the three physical vectors are allocated and published. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLFrontInductiveBlockStored AguaLFrontInductiveRecLimits.
Import AguaLFrontInductiveBlockStored AguaLFrontInductiveRecLimits.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockRecLimits.
Definition BlockRecLimits(record:BlockState):=Forall RecLimits(snd(fst record)).
End AguaLFrontInductiveBlockRecLimits.
