(** Physical separation for the four fields of a fresh memo record. These
    bounds follow from real memo storage and do not exclude wrapped inputs
    without justification. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoGeometry.
Import X64Words AguaL AguaLArenaMemoGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRecordGeometry.
Local Opaque U W.
Theorem memo_address_injective a b x y :
  U a<4611686018427387904 -> U b<4611686018427387904 -> 0<=x<4 -> 0<=y<4 ->
  memoAddress a x=memoAddress b y -> a=b /\ x=y.
Proof.
  intros A B X Y Equal.
  assert (Fields:x=y).
  { apply (f_equal (fun w=>U w mod 4)) in Equal;rewrite !memo_field_residue in Equal by assumption;exact Equal. }
  subst y;split;[|reflexivity];apply (f_equal U) in Equal.
  rewrite !memo_address_unsigned in Equal by assumption;apply U_injective;lia.
Qed.
Theorem memo_address_different_slot a b x y :
  U a<4611686018427387904 -> U b<4611686018427387904 -> 0<=x<4 -> 0<=y<4 ->
  a<>b -> memoAddress a x<>memoAddress b y.
Proof. intros A B X Y Different Equal;exact (Different (proj1 (memo_address_injective a b x y A B X Y Equal))). Qed.
Theorem memo_address_different_field a b x y :
  0<=x<4 -> 0<=y<4 -> x<>y -> memoAddress a x<>memoAddress b y.
Proof.
  intros X Y Different Equal;apply Different;apply (f_equal (fun w=>U w mod 4)) in Equal.
  rewrite !memo_field_residue in Equal by assumption;exact Equal.
Qed.
Theorem memo_address_not_header slot field header :
  1<=U slot<4611686018427387904 -> 0<=field<4 -> 0<=header<3 ->
  memoAddress slot field<>W header.
Proof.
  intros Slot Field Header Equal;apply (f_equal U) in Equal.
  rewrite memo_address_unsigned,U_W,Z.mod_small in Equal by (unfold wordModulus;lia);lia.
Qed.
Theorem memo_control_successor_distinct counter : add counter (W 1)<>counter.
Proof.
  intro Equal;apply (f_equal U) in Equal;rewrite add_unsigned in Equal;change (U (W 1)) with 1 in Equal.
  pose proof (U_range counter) as Range;destruct (Z.eq_dec (U counter+1) wordModulus) as [Last|Before].
  - rewrite Last,Z.mod_same in Equal by (unfold wordModulus;lia);unfold wordModulus in *;lia.
  - rewrite Z.mod_small in Equal;unfold wordModulus in *;lia.
Qed.
Print Assumptions memo_address_injective.
Print Assumptions memo_control_successor_distinct.
End AguaLArenaMemoRecordGeometry.
