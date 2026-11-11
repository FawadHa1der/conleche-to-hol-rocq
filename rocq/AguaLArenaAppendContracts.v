(** The pinned StoreLib instance contracts, kept explicit until each concrete
    record schema discharges them. They describe record words, not execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendContracts.
Definition PushRoom s m t := U (count s m t)<nodeCapacity s /\
  U (recordWidth s)*(U (count s m t)+1)<=Z.of_nat (List.length (words m (tierA (recordArray s) t))).
Definition OutsideEqual s m m' :=
  (forall b,b<>tierA (recordArray s) (W 0) -> b<>tierA (recordArray s) (W 1) ->
    b<>tierA (slotArray s) (W 0) -> b<>tierA (slotArray s) (W 1) -> b<>tier0 1 ->
    words m' b=words m b) /\ readWord m' (tier0 1) (W 0)=readWord m (tier0 1) (W 0).
Definition RecordFrame A s (R:mem->word->word->A->Prop) (hash:mem->word->word->word) := forall m m' t i,
  OutsideEqual s m m' ->
  (forall f,U f<U (recordWidth s) -> field s m' t i f=field s m t i f) ->
  (forall a,R m t i a -> R m' t i a) /\ hash m' t i=hash m t i.
Definition KeyFrame s (hash:mem->word->word->word) (KP:mem->word->word->word->Prop) := forall m m' t i,
  (forall f,U f<U (recordWidth s) -> field s m' t i f=field s m t i f) ->
  hash m' t i=hash m t i -> forall key,KP m t i key -> KP m' t i key.
Definition NewRecord A s (R:mem->word->word->A->Prop) (hash:mem->word->word->word) (KP:mem->word->word->word->Prop) m vs key qhash q := forall t j,
  U t<2 -> PushRoom s m t -> (t=W 0 -> readWord m (tier0 1) (W 1)=W 0) ->
  R (appendRecord s m t vs j (count s m t) q) t (count s m t) key /\
  hash (appendRecord s m t vs j (count s m t) q) t (count s m t)=qhash /\
  KP (appendRecord s m t vs j (count s m t) q) t (count s m t) q.
End AguaLArenaAppendContracts.
