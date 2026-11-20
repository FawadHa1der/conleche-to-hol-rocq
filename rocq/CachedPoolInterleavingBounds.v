(** The projection carries index bounds through publication stutters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import CachedPoolInterleaving CachedPoolInterleavingValid
 CachedPoolInterleavingRefinement CachedPoolSchedule CachedPoolScheduleBounds.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingBounds.
Import CachedPoolInterleaving.
Definition Holds mode fe pcs s:=valid mode fe pcs s /\ CachedPoolScheduleBounds.Holds(length pcs)(project s).
Lemma initial_holds mode fe pcs count:Holds mode fe pcs(initial count(length pcs)).
Proof.
 split;[apply CachedPoolInterleavingValid.initial_valid|rewrite project_initial;apply CachedPoolScheduleBounds.initial_holds].
Qed.
Theorem tick mode fe pcs s w out:Holds mode fe pcs s->CachedPoolInterleaving.tick mode fe pcs w s=Some out->Holds mode fe pcs out.
Proof.
 intros[Good Bounds]Run;split;[eapply CachedPoolInterleavingValid.tick_valid;eauto|].
 destruct(CachedPoolInterleavingRefinement.tick mode fe pcs s w out Good Run)as[Same|Step].
 - rewrite Same;exact Bounds.
 - eapply CachedPoolScheduleBounds.tick;eauto.
Qed.
Theorem available mode fe pcs s w t:Holds mode fe pcs s->nth_error(workers s)w=Some t->done t=false->
 exists out,CachedPoolInterleaving.tick mode fe pcs w s=Some out.
Proof.
 intros[Good Bounds]At Active.
 assert(Current:CachedPoolScheduleBounds.Good(length pcs)(CachedPoolSchedule.cursor(project s))(projectWorker t)).
 {apply Forall_forall with(x:=projectWorker t)in Bounds;[exact Bounds|eapply nth_error_In;exact(project_at s w t At)]. }
 unfold CachedPoolInterleaving.tick;rewrite At;destruct t as[fuel stage history result];cbn[phase remaining claims rows].
 unfold done in Active;cbn[phase]in Active.
 destruct stage as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - eexists;reflexivity.
 - destruct(nth_error pcs(cursor s));eexists;reflexivity.
 - eexists;reflexivity.
 - destruct Current as[_[_ Valid]].
   cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolScheduleBounds.Valid]in Valid.
   destruct(nth_error pcs k)as[pc|]eqn:Found;[destruct(k<?observed);eexists;reflexivity|apply nth_error_None in Found;lia].
 - eexists;reflexivity.
 - eexists;reflexivity.
Qed.
End CachedPoolInterleavingBounds.
Print Assumptions CachedPoolInterleavingBounds.available.
