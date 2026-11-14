(** The actual page lookup includes its exact out-of-range behavior. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeysFind ExportRoundsSegment ExportRoundsPageBuild ExportRoundsPageMeaning ExportRoundsPageSlots.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPageLookup.
Theorem lookup A default prior s lo hi p k:lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->length(ExportRoundsSegment.tabs s)<length(ExportRoundsSegment.starts s)->k<4096->
 nth_error(ExportRoundsPageBuild.pageOf A default prior s lo hi p)k=
 if p*4096+k<?hi then Some(ExportRoundsPageMeaning.entry A default prior s lo(p*4096+k))else None.
Proof.
 intros Bounds Order Length K;destruct(p*4096+k<?hi)eqn:Inside.
 - apply Nat.ltb_lt in Inside;apply ExportRoundsPageSlots.slot;try assumption;lia.
 - apply Nat.ltb_ge in Inside;apply nth_error_None;rewrite ExportRoundsPageSlots.length by assumption;lia.
Qed.
End ExportRoundsPageLookup.
Print Assumptions ExportRoundsPageLookup.lookup.
