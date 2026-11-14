(** A concrete selected-array prefix frame implies the physical tagged-pool
    prefix relation across both legal pool tiers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaGrowthFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolPrefixFrame.
Local Opaque word byte U W poolTier poolIndex.
Lemma pool_tier_binary address : U address<2199023255552 ->
  U(poolTier address)=0 \/ U(poolTier address)=1.
Proof.
  intro Bound;rewrite pool_tier_unsigned.
  assert(Lower:0<=U address/1099511627776)by(apply Z.div_pos;[apply(U_range _)|lia]).
  assert(Upper:U address/1099511627776<2)by(apply Z.div_lt_upper_bound;lia).
  lia.
Qed.
Lemma pool_tier_array_apart address top : U address<2199023255552 -> U top<2199023255552 ->
  U(poolTier address)<>U(poolTier top) -> tierA 0(poolTier address)<>tierA 0(poolTier top).
Proof.
  intros Address Top Apart;destruct(pool_tier_binary address Address)as[A|A];
    destruct(pool_tier_binary top Top)as[T|T];try(congruence);
    unfold tierA;rewrite A,T;discriminate.
Qed.
Theorem pool_prefix_from_tier m final top : U top<2199023255552 ->
  GrowthFrame(tierA 0(poolTier top))m final ->
  (forall x,U x<U(poolIndex top) ->
    readWord final(tierA 0(poolTier top))x=readWord m(tierA 0(poolTier top))x) ->
  PoolPrefixAgree m final top.
Proof.
  intros Top Frame Prefix address Before.
  destruct(Z.eq_dec(U(poolTier address))(U(poolTier top)))as[Same|Apart].
  - assert(Tier:poolTier address=poolTier top)by(apply U_injective;exact Same).
    unfold poolRead;rewrite Tier;apply Prefix.
    pose proof(Z.div_mod (U address)1099511627776 ltac:(lia))as A.
    pose proof(Z.div_mod (U top)1099511627776 ltac:(lia))as T.
    rewrite <-!pool_tier_unsigned,<-!pool_index_unsigned in A,T;lia.
  - unfold poolRead,readWord;rewrite(growth_words _ _ _ Frame).
    + reflexivity.
    + apply pool_tier_array_apart;lia.
Qed.
Print Assumptions pool_prefix_from_tier.
End AguaLFrontPoolPrefixFrame.
