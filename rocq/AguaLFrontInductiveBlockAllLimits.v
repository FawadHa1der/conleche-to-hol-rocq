(** All three ordered record families retain the bounds derived by the actual
    decimal readers; no bound is inferred from a word after truncation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLFrontInductiveBlockStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveTypeLimits AguaLFrontInductiveCtorLimits.
Import AguaLFrontInductiveBlockStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveTypeLimits AguaLFrontInductiveCtorLimits.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockAllLimits.
Definition BlockAllLimits(record:BlockState):=
 Forall CtorLimits(fst(fst record)) /\ Forall RecLimits(snd(fst record)) /\ Forall TypeLimits(snd record).
End AguaLFrontInductiveBlockAllLimits.
