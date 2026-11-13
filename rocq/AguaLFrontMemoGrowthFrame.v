(** The complete growth model preserves the dense table and frontier; only
    the separate memo array and memo live-count control word can change. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoRehashFrame AguaLArenaMemoGrowModel AguaLFrontPrefixFrame.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoRehashFrame AguaLArenaMemoGrowModel AguaLFrontPrefixFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemoGrowthFrame.
Local Opaque U W add mul eqb evalBin memoRehash memoGrowMemory.
Theorem front_memo_growth_frame array counter schema epoch base count m final moved :
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  memoGrowAt schema epoch base count m=Some(final,moved) -> FrontPrefixFrame array counter m final.
Proof.
  intros DenseCtl Ctl Array Counter Run;unfold memoGrowAt in Run.
  destruct (eqb (mul count (W 2)) (W 0));[discriminate|].
  destruct (U (evalBin BShr (len64 m (tier0 (memoArray schema))) (W 2)) <? U (add (add base count) (mul count (W 2))));[discriminate|].
  destruct (memoRehash (memoArray schema) epoch (add base count) (mul count (W 2)) base (W 0) m) as [[middle live]|] eqn:Rehash;[|discriminate].
  injection Run as Memory Count;subst final moved.
  eapply front_prefix_frame_trans.
  - apply (front_prefix_growth_frame array counter schema m middle Array Ctl);eapply memo_rehash_frame;exact Rehash.
  - apply front_prefix_header_frame;assumption.
Qed.
Print Assumptions front_memo_growth_frame.
End AguaLFrontMemoGrowthFrame.
