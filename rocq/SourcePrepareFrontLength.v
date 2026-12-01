(** The prelude pass publishes exactly one row for each requested prelude. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePrepareFront.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrepareFrontLength.
Theorem length_front:forall pre ds,List.length(fst(SourcePrepareFront.front pre ds))=List.length pre.
Proof.
 induction pre as[|head pre IH];intro ds;[reflexivity|].
 cbn[SourcePrepareFront.front];destruct(SourcePrepareFront.pick(SourcePrepareFront.key head)ds)as[chosen remaining].
 specialize(IH remaining);destruct(SourcePrepareFront.front pre remaining)as[front rest];cbn[fst]in IH|-*.
 cbn[List.length];rewrite IH;reflexivity.
Qed.
End SourcePrepareFrontLength.
Print Assumptions SourcePrepareFrontLength.length_front.
