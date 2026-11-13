(** Region bounds independent of the currently installed header, needed
    while the growth loop is filling its new region before naming it. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoProbeHit AguaLArenaMemoGrowBounds.
Import X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoProbeHit AguaLArenaMemoGrowBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRange.
Local Opaque U W add mul.
Theorem memo_range_small array m base count j : MemoRange array m base count -> InRegion base count j ->
  1<=U j<4611686018427387904.
Proof.
  intros [Base [Count End]] [Lower Upper];pose proof (U_range (len64 m (tier0 array))) as LR.
  assert (U (len64 m (tier0 array))/4<4611686018427387904) by (apply Z.div_lt_upper_bound;unfold wordModulus in LR;lia);lia.
Qed.
Theorem memo_range_record array m base count j : MemoRange array m base count -> InRegion base count j ->
  forall field,0<=field<4 -> bound (memoAddress j field) (words m (tier0 array))=true.
Proof.
  intros Range Inside field Field;pose proof (memo_range_small array m base count j Range Inside) as Small.
  destruct Range as [Base [Count End]];unfold InRegion in Inside.
  unfold bound;apply Z.ltb_lt;rewrite memo_address_unsigned by lia.
  pose proof (Z.div_mod (U (len64 m (tier0 array))) 4 ltac:(lia)) as Division.
  pose proof (Z.mod_pos_bound (U (len64 m (tier0 array))) 4 ltac:(lia)) as Mod.
  assert (Length:U (len64 m (tier0 array))<=Z.of_nat (List.length (words m (tier0 array)))).
  { unfold len64;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. }
  lia.
Qed.
Theorem memo_range_offset array m base count cursor : MemoRange array m base count -> U cursor<U count ->
  InRegion base count (add base cursor).
Proof.
  intros [Base [Count End]] Cursor;pose proof (U_range cursor) as CR;pose proof (U_range (len64 m (tier0 array))) as LR.
  assert (U (len64 m (tier0 array))/4<wordModulus) by (apply Z.div_lt_upper_bound;unfold wordModulus in *;lia).
  unfold InRegion;rewrite add_unsigned,Z.mod_small;unfold wordModulus in *;lia.
Qed.
Theorem memo_range_run array m base count key1 key2 distance : MemoRange array m base count ->
  InRegion base count (memoRun base count key1 key2 distance).
Proof.
  intro Range;unfold memoRun;apply (memo_range_offset array m base count);[exact Range|].
  apply walk_bounded,memo_home_bounded;exact (proj1 (proj2 Range)).
Qed.
Print Assumptions memo_range_record.
Print Assumptions memo_range_run.
End AguaLArenaMemoRange.
