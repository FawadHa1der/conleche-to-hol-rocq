(** Actual region membership supplies nonzero slot indices, no-wrap address
    arithmetic and bounds for all four checked record stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLFrontSparseOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLFrontSparseOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRecordBounds.
Local Opaque U W.
Theorem memo_region_record_bounds schema m slot :
  MemoRegionOK schema m -> InRegion (memoBase schema m) (memoCount schema m) slot ->
  1<=U slot<4611686018427387904 /\
  forall field,0<=field<4 -> bound (memoAddress slot field) (words m (tier0 (memoArray schema)))=true.
Proof.
  intros Region Inside;pose proof (memo_region_slot_small schema m slot Region Inside) as Small.
  destruct Region as [[Zero|[Base End]] _];unfold InRegion in Inside;[lia|].
  split;[lia|];intros field Field;unfold bound;apply Z.ltb_lt.
  rewrite memo_address_unsigned by assumption.
  unfold memoSlots in End.
  pose proof (Z.div_mod (U (len64 m (tier0 (memoArray schema)))) 4 ltac:(lia)) as Division.
  pose proof (Z.mod_pos_bound (U (len64 m (tier0 (memoArray schema)))) 4 ltac:(lia)) as Mod.
  assert (Length:U (len64 m (tier0 (memoArray schema)))<=Z.of_nat (List.length (words m (tier0 (memoArray schema))))).
  { unfold len64;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. }
  lia.
Qed.
Print Assumptions memo_region_record_bounds.
End AguaLArenaMemoRecordBounds.
