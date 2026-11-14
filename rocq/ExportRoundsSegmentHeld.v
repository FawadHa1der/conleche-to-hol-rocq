(** A segment entry at any containing interval is the actual optimized lookup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeysFind ExportRoundsSegment ExportRoundsSegmentLookup.
Import ListNotations ExportRoundsSegment.
Unset Implicit Arguments.
Module ExportRoundsSegmentHeld.
Theorem get_holds A(s:Seg A)c j:ExportRoundsKeysFind.Ordered(starts s)->length(tabs s)<length(starts s)->
 c<length(tabs s)->holds A s c j=true->get A s j=atC A s c j.
Proof.
 intros Order Length Bound Here;rewrite ExportRoundsSegmentLookup.get_eq_slow by assumption.
 unfold getSlow,slowGo;apply ExportRoundsSegmentLookup.slow_at;try lia;[|exact Here].
 intros i Before;unfold holds in *;apply Bool.andb_true_iff in Here as[Low High];apply Nat.leb_le in Low.
 assert(Stop:(j<?nth(S i)(starts s)0)=false).
 {apply Nat.ltb_ge;pose proof(Order(S i)c ltac:(lia)ltac:(lia));lia. }
 rewrite Stop;apply Bool.andb_false_r.
Qed.
End ExportRoundsSegmentHeld.
Print Assumptions ExportRoundsSegmentHeld.get_holds.
