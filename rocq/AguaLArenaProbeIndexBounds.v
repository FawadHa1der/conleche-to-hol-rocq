(** A real successful probe returns the untruncated live row index. Keeping
    this bound is necessary when relating returned words, rather than only
    their 32-bit decodings, to the recursive arena graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeHit AguaLArenaStoreProbe.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeHit AguaLArenaStoreProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeIndexBounds.
Local Opaque U W sub add.
Theorem store_probe_hit_index_bounds A D k schema eq R hash KP m t tb mt ex q qhash i j d :
  TierRelation A D k schema eq R hash KP m t tb -> TierLayout schema m t ->
  storeProbe schema m t mt ex q qhash=[W 1;i;j;d] ->
  U i<U (count schema m t) /\ U i<nodeCapacity schema.
Proof.
  intros [Count [Cap [Room [Records [Forward [Back [SlotBounds Rest]]]]]]] Layout Hit.
  destruct Layout as [_ [Minimum _]].
  assert (Home:U (home qhash (slotCount (slotArray schema) m t))<U (slotCount (slotArray schema) m t)).
  { apply home_bounded; lia. }
  unfold storeProbe in Hit.
  destruct (probe_hit _ mt ex q (slotBase m t) (slotCount (slotArray schema) m t)
    (slotStart (slotArray schema) m t) _ (W 0) i j d Home Hit)
    as [J [Distance [Nonzero [Index Tail]]]].
  rewrite store_probe_value in Nonzero,Index.
  assert (Bound:U i<Z.of_nat (List.length (nodes tb))).
  { rewrite <-Index; apply live_index; [exact Nonzero|apply SlotBounds; exact J]. }
  split; [rewrite Count; exact Bound|lia].
Qed.
Print Assumptions store_probe_hit_index_bounds.
End AguaLArenaProbeIndexBounds.
