(** Actual multiword multiply/add preserves every pool address preceding
    its allocated slice, throughout all checked limb writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLFrontPoolRoom AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool
 AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatDecRoom.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLFrontPoolRoom AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool
 AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatDecRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadPrefix.
Local Opaque U W add poolTier poolIndex poolRead.
Theorem nat_mad_next_prefix m offset multiplier carry position value final:
 U offset<2199023255552->PoolSmall m->PoolRoom m offset position->
 natMadNext m offset multiplier carry position(poolTier offset)(poolIndex offset)=Some(value,final)->PoolPrefixAgree m final offset.
Proof.
 intros Top Small Room;unfold natMadNext;destruct(getZ _ _)as[x|];[|discriminate];destruct(bound _ _);[|discriminate].
 intro Run;injection Run as Value Final;subst final;apply universe_put_cell_prefix;assumption.
Qed.
Theorem nat_mad_model_prefix fuel m offset length multiplier carry position value final:
 U offset<2199023255552->PoolSmall m->PoolRoom m offset length->
 natMadModel fuel m offset length multiplier carry position(poolTier offset)(poolIndex offset)=Some(value,final)->PoolPrefixAgree m final offset.
Proof.
 revert m carry position value final;induction fuel as[|fuel IH];intros m carry position value final Top Small Room Run;[discriminate|].
 cbn[natMadModel]in Run;destruct(U position<?U length)eqn:More.
 - apply Z.ltb_lt in More;destruct(natMadNext _ _ _ _ _ _ _)as[[next after]|]eqn:Next;[|discriminate].
   assert(PositionRoom:PoolRoom m offset position)by(unfold PoolRoom in *;lia).
   pose proof(nat_mad_next_prefix _ _ _ _ _ _ _ Top Small PositionRoom Next)as Prefix.
   pose proof(proj1(nat_mad_next_frame _ _ _ _ _ _ _ _ _ Next))as Frame.
   eapply pool_prefix_transitive;[exact Prefix|eapply IH;[exact Top|eapply pool_small_string_frame;[exact Frame|exact Small]|eapply pool_room_string_frame;[exact Frame|exact Room]|exact Run]].
 - injection Run as Value Final;subst final;apply pool_prefix_reflexive.
Qed.
End AguaLFrontNatMadPrefix.
Print Assumptions AguaLFrontNatMadPrefix.nat_mad_model_prefix.
