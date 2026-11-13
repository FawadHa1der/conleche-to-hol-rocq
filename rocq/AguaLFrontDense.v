(** The dense front-end ID tables use actual packed 32-bit lanes. Writing a
    handle returns its low32 bits at that ID and leaves other words unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64MemoryPacked AguaL AguaLHeapWrites AguaLPackedWrites AguaLArenaMemory.
Import ListNotations X64Words X64MemoryPacked AguaLHeapWrites AguaLPackedWrites AguaLArenaMemory AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDense.
Definition frontDenseRead m a i := half32 (readWord m (tier0 a) (W (U i/2))) i.
Local Opaque U W.
Theorem half32_written old i v : half32 (setHalf32 old i v) i=W (U v mod 4294967296).
Proof.
  unfold half32;rewrite setHalf32_unsigned;destruct (Z.eqb (U i mod 2) 0).
  - f_equal;rewrite Z.add_mod,Z.mul_mod,Z.mod_same,Z.mul_0_r,Z.mod_0_l,Z.add_0_l,Z.mod_mod,Z.mod_mod by discriminate;reflexivity.
  - f_equal;rewrite Z.div_add_l by discriminate.
    rewrite Z.div_small;[lia|apply Z.mod_pos_bound;lia].
Qed.
Theorem half32_preserved old i v j : (Z.eqb (U i mod 2) 0)<>(Z.eqb (U j mod 2) 0) ->
  half32 (setHalf32 old i v) j=half32 old j.
Proof.
  intro Different;unfold half32;rewrite setHalf32_unsigned;
    destruct (Z.eqb (U i mod 2) 0), (Z.eqb (U j mod 2) 0);try contradiction.
  - f_equal;rewrite Z.div_add_l by discriminate.
    rewrite (Z.div_small (U v mod 4294967296) 4294967296) by (apply Z.mod_pos_bound;lia);lia.
  - f_equal;rewrite Z.add_mod,Z.mul_mod,Z.mod_same,Z.mul_0_r,Z.mod_0_l,Z.add_0_l,Z.mod_mod,Z.mod_mod by discriminate;reflexivity.
Qed.
Theorem same_word_different_lane i j : i<>j -> U i/2=U j/2 ->
  (Z.eqb (U i mod 2) 0)<>(Z.eqb (U j mod 2) 0).
Proof.
  intros Different Word Same;apply Different,U_injective.
  pose proof (Z.div_mod (U i) 2 ltac:(discriminate)) as I.
  pose proof (Z.div_mod (U j) 2 ltac:(discriminate)) as J.
  pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia)) as IM.
  pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)) as JM.
  destruct (Z.eqb (U j mod 2) 0) eqn:Parity.
  - apply Z.eqb_eq in Same,Parity;lia.
  - apply Z.eqb_neq in Same,Parity;lia.
Qed.
Theorem front_dense_write_self m a i v : bound (W (U i/2)) (words m (tier0 a))=true ->
  frontDenseRead (set32 m (tier0 a) i v) a i=W (U v mod 4294967296).
Proof.
  intro Bound;unfold frontDenseRead,set32;rewrite read_word_set64,tierEq_self,X64Words.eqb_refl,Bound.
  apply half32_written.
Qed.
Theorem front_dense_write_handle m a i v : U v<4294967296 -> bound (W (U i/2)) (words m (tier0 a))=true ->
  frontDenseRead (set32 m (tier0 a) i v) a i=v.
Proof.
  intros Small Bound;rewrite front_dense_write_self by exact Bound;rewrite Z.mod_small;[apply W_U|pose proof (U_range v);lia].
Qed.
Theorem front_dense_write_other_word m a i v j : U i/2<>U j/2 ->
  frontDenseRead (set32 m (tier0 a) i v) a j=frontDenseRead m a j.
Proof.
  intro Other;unfold frontDenseRead,set32;rewrite read_word_set64_index;[reflexivity|].
  intro Same;apply (f_equal U) in Same;rewrite !half_index_unsigned in Same;contradiction.
Qed.
Theorem front_dense_write_other m a i v j : i<>j ->
  frontDenseRead (set32 m (tier0 a) i v) a j=frontDenseRead m a j.
Proof.
  intro Different;destruct (Z.eq_dec (U i/2) (U j/2)) as [Same|Other].
  - unfold frontDenseRead,set32;rewrite read_word_set64,tierEq_self,Same,X64Words.eqb_refl.
    destruct (bound (W (U j/2)) (words m (tier0 a))) eqn:Bound;[|reflexivity].
    apply half32_preserved,same_word_different_lane;assumption.
  - apply front_dense_write_other_word;exact Other.
Qed.
Theorem front_dense_read_result m a i v : ld32 m (tier0 a) i=Ok v -> frontDenseRead m a i=v.
Proof.
  unfold ld32;destruct (getZ (words m (tier0 a)) (U i/2)) as [old|] eqn:Read;
    cbn [checked bind];[|discriminate].
  intro Result;injection Result as Value;subst v;unfold frontDenseRead,readWord,getD;rewrite half_index_unsigned,Read;reflexivity.
Qed.
Print Assumptions front_dense_write_handle.
Print Assumptions front_dense_write_other.
Print Assumptions front_dense_read_result.
End AguaLFrontDense.
