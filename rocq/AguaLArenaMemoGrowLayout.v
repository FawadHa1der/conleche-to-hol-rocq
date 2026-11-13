(** Installing a grown header gives the actual new region coordinates and
    leaves its epoch unchanged, with header bounds derived from the region. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRecordGeometry
  AguaLArenaMemoGrowBounds AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts.
Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRecordGeometry
  AguaLArenaMemoGrowBounds AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowLayout.
Local Opaque U W add mul eqb.
Theorem memo_range_header_bounds array m base count : MemoRange array m base count ->
  forall field,0<=field<3 -> bound (W field) (words m (tier0 array))=true.
Proof.
  intros [Base [Count End]] field Field;unfold bound;apply Z.ltb_lt.
  rewrite U_W,Z.mod_small by (unfold wordModulus;lia).
  pose proof (Z.div_mod (U (len64 m (tier0 array))) 4 ltac:(lia)) as Division.
  pose proof (Z.mod_pos_bound (U (len64 m (tier0 array))) 4 ltac:(lia)) as Mod.
  assert (Length:U (len64 m (tier0 array))<=Z.of_nat (List.length (words m (tier0 array)))).
  { unfold len64;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. }
  lia.
Qed.
Theorem memo_grow_layout schema m base count live : memoArray schema<>1%nat -> MemoRange (memoArray schema) m base count ->
  let final:=memoGrowMemory schema m (memoStamp schema m) base count live in
  memoStamp schema final=memoStamp schema m /\ memoBase schema final=base /\
  memoCount schema final=count /\ memoSlots schema final=memoSlots schema m.
Proof.
  intros Ctl Range;cbn zeta.
  pose proof (memo_range_header_bounds (memoArray schema) m base count Range) as Bounds.
  assert (Stamp:memoStamp schema (memoGrowMemory schema m (memoStamp schema m) base count live)=memoStamp schema m).
  { unfold memoStamp at 1;rewrite memo_grow_memory_control by (exact Ctl || apply memo_control_successor_distinct);reflexivity. }
  split;[exact Stamp|split].
  - unfold memoBase;rewrite Stamp,memo_grow_memory_header by (try exact Ctl;try exact Bounds;lia).
    cbn [Z.eqb];rewrite X64Words.eqb_refl,memo_grow_memory_header by (try exact Ctl;try exact Bounds;lia);reflexivity.
  - split.
    + unfold memoCount;rewrite Stamp,memo_grow_memory_header by (try exact Ctl;try exact Bounds;lia).
      cbn [Z.eqb];rewrite X64Words.eqb_refl,memo_grow_memory_header by (try exact Ctl;try exact Bounds;lia);reflexivity.
    + unfold memoSlots,len64;rewrite memo_grow_memory_size;reflexivity.
Qed.
Print Assumptions memo_grow_layout.
End AguaLArenaMemoGrowLayout.
