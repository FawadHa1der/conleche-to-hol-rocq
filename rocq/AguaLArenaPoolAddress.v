(** The actual 40-bit pool index and remaining tier bits, with a proved
    same-slice addition law for the resolved loads used by string readers. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaHandleBitOps.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolAddress.
Local Opaque U W.
Theorem pool_index_unsigned o : U (poolIndex o)=U o mod 1099511627776.
Proof.
  unfold poolIndex; change 1099511627775 with (Z.ones 40).
  rewrite (word_and_ones o 40 ltac:(lia) ltac:(change (0<=1099511627775<wordModulus); unfold wordModulus; lia)).
  change (U (W (U o mod 1099511627776))=U o mod 1099511627776).
  rewrite U_W; apply Z.mod_small; pose proof (Z.mod_pos_bound (U o) 1099511627776 ltac:(lia)); unfold wordModulus; lia.
Qed.
Theorem pool_index_bound o : 0<=U (poolIndex o)<1099511627776.
Proof. rewrite pool_index_unsigned; apply Z.mod_pos_bound; lia. Qed.
Theorem pool_tier_unsigned o : U (poolTier o)=U o/1099511627776.
Proof. unfold poolTier; rewrite word_shift_value by lia; reflexivity. Qed.
Theorem pool_slice_add_unsigned o i : U (poolIndex o)+U i<1099511627776 -> U (add o i)=U o+U i.
Proof.
  rewrite pool_index_unsigned; intro Bound; rewrite add_unsigned; apply Z.mod_small.
  pose proof (U_range o) as O; pose proof (U_range i) as I.
  pose proof (Z.div_mod (U o) 1099511627776 ltac:(lia)) as Split.
  assert (Q:U o/1099511627776<16777216).
  { apply Z.div_lt_upper_bound; [lia|unfold wordModulus in O; lia]. }
  unfold wordModulus in *; lia.
Qed.
Theorem pool_slice_tier o i : U (poolIndex o)+U i<1099511627776 -> poolTier (add o i)=poolTier o.
Proof.
  intro Bound; apply U_injective; rewrite !pool_tier_unsigned,pool_slice_add_unsigned by exact Bound.
  rewrite pool_index_unsigned in Bound; symmetry; apply Z.div_unique with (r:=U o mod 1099511627776+U i).
  - left; pose proof (U_range i); pose proof (Z.mod_pos_bound (U o) 1099511627776 ltac:(lia)); lia.
  - pose proof (Z.div_mod (U o) 1099511627776 ltac:(lia)); lia.
Qed.
Theorem pool_slice_index o i : U (poolIndex o)+U i<1099511627776 -> poolIndex (add o i)=add (poolIndex o) i.
Proof.
  intro Bound; apply U_injective; rewrite pool_index_unsigned,pool_slice_add_unsigned by exact Bound.
  assert (Index:U (add (poolIndex o) i)=U (poolIndex o)+U i).
  { rewrite add_unsigned; apply Z.mod_small; pose proof (pool_index_bound o); pose proof (U_range i); unfold wordModulus; lia. }
  rewrite Index.
  rewrite pool_index_unsigned; symmetry; apply Z.mod_unique with (q:=U o/1099511627776).
  - left; rewrite pool_index_unsigned in Bound; pose proof (U_range i); pose proof (Z.mod_pos_bound (U o) 1099511627776 ltac:(lia)); lia.
  - pose proof (Z.div_mod (U o) 1099511627776 ltac:(lia)); lia.
Qed.
Theorem pool_read_resolved m o i : U (poolIndex o)+U i<1099511627776 ->
  poolRead m (add o i)=readWord m (tierA 0 (poolTier o)) (add (poolIndex o) i).
Proof. intro Bound; unfold poolRead; now rewrite pool_slice_tier,pool_slice_index by exact Bound. Qed.
Print Assumptions pool_read_resolved.
End AguaLArenaPoolAddress.
