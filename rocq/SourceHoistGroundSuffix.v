(** Exact suffix advancement for the source dependency-name fold. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceHoistTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistGroundSuffix.
Theorem next_name (grounds:list Name) position name:
 nth_error grounds position=Some name->
 skipn position grounds=name::skipn(S position)grounds.
Proof.
 revert grounds;induction position as[|position IH];intros[|first rest] Found;
 cbn[nth_error skipn]in *;try discriminate.
 - injection Found as Same;subst first;reflexivity.
 - exact(IH rest Found).
Qed.
Theorem fold_step declarations index grounds position name targets:
 nth_error grounds position=Some name->
 fold_left(SourceHoistTargets.ground declarations index)(skipn position grounds)targets=
 fold_left(SourceHoistTargets.ground declarations index)(skipn(S position)grounds)
  (SourceHoistTargets.ground declarations index targets name).
Proof. intro Found;rewrite(next_name grounds position name Found);reflexivity. Qed.
Theorem finished declarations index grounds position targets:
 (length grounds<=position)%nat->
 fold_left(SourceHoistTargets.ground declarations index)(skipn position grounds)targets=targets.
Proof. intro Bound;rewrite skipn_all2 by exact Bound;reflexivity. Qed.
End SourceHoistGroundSuffix.
Print Assumptions SourceHoistGroundSuffix.fold_step.
