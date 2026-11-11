(** Logical occupied-slot/key/reachability invariant after the actual append.
    Hash and key predicates have the usual record-instance frame contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend
  AguaLArenaAppendLayout AguaLArenaAppendSlots.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend
  AguaLArenaAppendLayout AguaLArenaAppendSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendSlotInvariant.
Local Opaque U W add mul sub eqb.
Theorem append_slots_invariant s hash KP m t n vs j c q qhash distance :
  SchemaWF s -> U t<2 -> TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U c=Z.of_nat n -> U c<1073741824 ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  SlotsOK s hash KP m t n -> slotValue s m t j=W 0 ->
  j=walk (slotCount (slotArray s) m t) (home qhash (slotCount (slotArray s) m t)) distance ->
  (forall e,(e<distance)%nat -> slotValue s m t
    (walk (slotCount (slotArray s) m t) (home qhash (slotCount (slotArray s) m t)) e)<>W 0) ->
  (forall i,U i<Z.of_nat n -> hash (appendRecord s m t vs j c q) t i=hash m t i) ->
  hash (appendRecord s m t vs j c q) t c=qhash ->
  (forall i key,U i<Z.of_nat n -> KP m t i key -> KP (appendRecord s m t vs j c q) t i key) ->
  KP (appendRecord s m t vs j c q) t c q ->
  SlotsOK s hash KP (appendRecord s m t vs j c q) t (Datatypes.S n).
Proof.
  intros WF T Layout J Count C Base [Bounds [Keys Reach]] Free Position Before HashOld HashNew KeyOld KeyNew.
  pose proof (proj1 (append_slot_metadata s m t t vs j c q WF T T Layout J)) as NNew.
  assert (Values:forall k,U k<U (slotCount (slotArray s) m t) ->
    slotValue s (appendRecord s m t vs j c q) t k=if eqb j k then add c (W 1) else slotValue s m t k).
  { intros k K; apply append_slot_value_same; assumption. }
  assert (NewKeys:forall k,U k<U (slotCount (slotArray s) m t) ->
    slotKey s (appendRecord s m t vs j c q) t k=if eqb j k then q else slotKey s m t k).
  { intros k K; apply append_slot_key_same; assumption. }
  destruct (small_successor c C) as [NewLive Cancel].
  assert (Next:U (add c (W 1))=Z.of_nat n+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small; [lia|pose proof (U_range c); unfold wordModulus; lia]. }
  pose proof Layout as [_ [Minimum _]].
  assert (WalkBound:forall h e,U (walk (slotCount (slotArray s) m t)
      (home h (slotCount (slotArray s) m t)) e)<U (slotCount (slotArray s) m t)).
  { intros; apply walk_bounded,home_bounded; lia. }
  assert (KeepLive:forall k,U k<U (slotCount (slotArray s) m t) -> slotValue s m t k<>W 0 ->
    slotValue s (appendRecord s m t vs j c q) t k<>W 0).
  { intros k K Live; rewrite Values by exact K; destruct (eqb j k); assumption. }
  unfold SlotsOK; rewrite NNew; split.
  - intros k K; rewrite Values by exact K; destruct (eqb j k);
      [rewrite Next,Nat2Z.inj_succ; lia|pose proof (Bounds k K); rewrite Nat2Z.inj_succ; lia].
  - split.
    + intros k K Live; rewrite Values in Live|-* by exact K; rewrite NewKeys by exact K.
      destruct (eqb j k) eqn:Same; [rewrite Cancel; exact KeyNew|].
      apply KeyOld; [apply live_index; [exact Live|apply Bounds; exact K]|apply Keys; assumption].
    + intros i I; rewrite Nat2Z.inj_succ in I.
      destruct (Z.eq_dec (U i) (U c)) as [Same|Different].
      * apply U_injective in Same; subst i; rewrite HashNew.
        exists distance; split.
        -- rewrite <-Position,Values by exact J; rewrite X64Words.eqb_refl; reflexivity.
        -- intros e E; apply KeepLive; [apply WalkBound|apply Before; exact E].
      * assert (Old:U i<Z.of_nat n) by lia; rewrite HashOld by exact Old.
        destruct (Reach i Old) as [d [At Prior]].
        exists d; split.
        -- rewrite Values by apply WalkBound.
           destruct (eqb j (walk (slotCount (slotArray s) m t)
             (home (hash m t i) (slotCount (slotArray s) m t)) d)) eqn:Same; [|exact At].
           apply eqb_spec in Same; rewrite <-Same,Free in At.
           assert (Small:U i<1073741824) by lia.
           pose proof (proj1 (small_successor i Small)); congruence.
        -- intros e E; apply KeepLive; [apply WalkBound|apply Prior; exact E].
Qed.
Print Assumptions append_slots_invariant.
End AguaLArenaAppendSlotInvariant.
