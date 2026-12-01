(** Finite target updates preserve every unrelated source slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistMarkLookup.
Theorem mark_at target:forall chosen index,
 chosen<List.length target->nth_error(SourceHoistWalk.mark chosen index target)chosen=Some(Some index).
Proof.
 induction target as[|head target IH];intros[|chosen]index Bound;cbn[List.length]in Bound;try lia;cbn[SourceHoistWalk.mark nth_error];auto;apply IH;lia.
Qed.
Theorem mark_other target:forall chosen index query,
 query<>chosen->nth_error(SourceHoistWalk.mark chosen index target)query=nth_error target query.
Proof.
 induction target as[|head target IH];intros[|chosen]index[|query]Different;try contradiction;cbn[SourceHoistWalk.mark nth_error];try reflexivity;apply IH;lia.
Qed.
End SourceHoistMarkLookup.
Print Assumptions SourceHoistMarkLookup.mark_other.
