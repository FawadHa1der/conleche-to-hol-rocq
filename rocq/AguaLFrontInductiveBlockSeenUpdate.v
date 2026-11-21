(** A checked source field extends the exact block seen-mask while transporting
    every earlier field through actual nested allocation and publication. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import AguaLFrontInductiveBlockStored.
Import ListNotations AguaLFrontInductiveBlockStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockSeenUpdate.
Theorem block_seen_update m final base seen record next index:
 (index<5)->BlockSeen m base seen record->BlockFieldStored final base index next->
 (forall other,other<5->index<>other->BlockFieldStored m base other record->BlockFieldStored final base other next)->
 BlockSeen final base(Nat.lor seen(2^index))next.
Proof.
 intros Index Seen New Other other Bound Bit;rewrite Nat.lor_spec,Nat.pow2_bits_eqb in Bit;apply Bool.orb_true_iff in Bit.
 destruct(Nat.eq_dec index other)as[->|Different];[exact New|].
 apply Other;[exact Bound|exact Different|apply Seen;[exact Bound|]].
 destruct Bit as[Old|NewBit];[exact Old|apply Nat.eqb_eq in NewBit;contradiction].
Qed.
End AguaLFrontInductiveBlockSeenUpdate.
Print Assumptions AguaLFrontInductiveBlockSeenUpdate.block_seen_update.
