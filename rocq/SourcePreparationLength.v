(** The physical input contains both the prelude and user suffix. Picking
    removes only suffix records, and hoisting preserves the resulting length. *)
From Stdlib Require Import Lists.List Sorting.Permutation micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront SourcePrepareFrontLength SourcePreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreparationLength.
Theorem pick_rest name ds:List.length(snd(SourcePrepareFront.pick name ds))<=List.length ds.
Proof.
 pose proof(SourcePrepareFront.pick_shape ds name)as Shape.
 destruct(SourcePrepareFront.pick name ds)as[[chosen|]rest];cbn[snd];
 [apply Permutation_length in Shape;cbn[List.length]in Shape;lia|rewrite Shape;lia].
Qed.
Theorem front_rest pre:forall ds,List.length(snd(SourcePrepareFront.front pre ds))<=List.length ds.
Proof.
 induction pre as[|head rest IH];intro ds;[reflexivity|].
 cbn[SourcePrepareFront.front];pose proof(pick_rest(SourcePrepareFront.key head)ds)as Pick.
 destruct(SourcePrepareFront.pick(SourcePrepareFront.key head)ds)as[chosen remaining];cbn[snd]in Pick.
 pose proof(IH remaining)as Later;destruct(SourcePrepareFront.front rest remaining)as[front suffix];cbn[snd]in Later|-*;lia.
Qed.
Theorem front_total pre ds:
 List.length(fst(SourcePrepareFront.front pre ds)++snd(SourcePrepareFront.front pre ds))<=List.length(pre++ds).
Proof.
 rewrite !app_length,SourcePrepareFrontLength.length_front;pose proof(front_rest pre ds);lia.
Qed.
Theorem hoist ds:List.length(fst(SourcePreparation.hoist ds))=List.length ds.
Proof. apply Permutation_length,SourcePreparation.hoist_permutation. Qed.
Theorem prepare pre ds:List.length(SourcePreparation.prepare pre ds)<=List.length(pre++ds).
Proof.
 pose proof(front_total pre ds)as Bound;unfold SourcePreparation.prepare,SourcePreparation.prepareD.
 destruct(SourcePrepareFront.front pre ds)as[front rest];cbn[fst snd]in Bound.
 pose proof(hoist(front++rest))as Length;destruct(SourcePreparation.hoist(front++rest))as[output moved];cbn[fst SourcePreparation.declarations]in Length|-*;lia.
Qed.
End SourcePreparationLength.
Print Assumptions SourcePreparationLength.prepare.
