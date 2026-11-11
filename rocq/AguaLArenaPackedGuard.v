(** The original packed-key guard derives both 32-bit bounds. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedGuard.
Lemma lor_bounded a b n : 0<n -> 0<=a<2^n -> 0<=b<2^n -> 0<=Z.lor a b<2^n.
Proof.
  intros N A B; assert (Pos:0<=Z.lor a b) by (apply Z.lor_nonneg; lia).
  split; [exact Pos|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [Zero|Nonzero]; [rewrite Zero; apply Z.pow_pos_nonneg; lia|].
  apply (proj2 (Z.log2_lt_pow2 (Z.lor a b) n ltac:(lia))).
  assert (Log:forall x,0<=x<2^n -> Z.log2 x<n).
  { intros x X; destruct (Z.eq_dec x 0); subst; [change (0<n); lia|].
    apply (proj1 (Z.log2_lt_pow2 x n ltac:(lia))); lia. }
  rewrite Z.log2_lor by lia; apply Z.max_lub_lt; apply Log; assumption.
Qed.
Local Opaque U W.
Theorem or_word_unsigned a b : U (evalBin BOr a b)=Z.lor (U a) (U b).
Proof.
  unfold evalBin; rewrite U_W,Z.mod_small; [reflexivity|].
  change (0<=Z.lor (U a) (U b)<2^64); apply lor_bounded; [lia|apply U_range|apply U_range].
Qed.
Theorem packed_guard_bounds a b : evalBin BShr (evalBin BOr a b) (W 32)=W 0 ->
  U a<4294967296 /\ U b<4294967296.
Proof.
  pose proof (U_range (evalBin BOr a b)) as OR.
  assert (Shift:U (evalBin BShr (evalBin BOr a b) (W 32))=U (evalBin BOr a b)/4294967296).
  { unfold evalBin at 1; change (U (W (Z.shiftr (U (evalBin BOr a b)) 32))=U (evalBin BOr a b)/4294967296).
    rewrite Z.shiftr_div_pow2 by lia; rewrite U_W,Z.mod_small; [reflexivity|].
    split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|unfold wordModulus in *; lia]]. }
  intro Guard; apply (f_equal U) in Guard; rewrite Shift in Guard.
  change (U (evalBin BOr a b)/4294967296=0) in Guard; rewrite or_word_unsigned in Guard.
  assert (High:Z.shiftr (Z.lor (U a) (U b)) 32=0).
  { rewrite Z.shiftr_div_pow2 by lia; exact Guard. }
  rewrite Z.shiftr_lor,Z.lor_eq_0_iff in High; destruct High as [A B].
  rewrite Z.shiftr_div_pow2 in A,B by lia.
  apply Z.div_small_iff in A,B; try discriminate; pose proof (U_range a); pose proof (U_range b); cbn in A,B; lia.
Qed.
Print Assumptions packed_guard_bounds.
End AguaLArenaPackedGuard.
