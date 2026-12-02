(** A finite visited-handle run is independent of the accumulated-name
    prefix; adding that prefix preserves the exact final reference order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLHoistHandleModel.
Import ListNotations X64Words AguaLArenaExprGraph AguaLHoistHandleModel.
Unset Implicit Arguments.
Module AguaLHoistHandlePrefix.
Theorem prefix names graph:
 (forall seen accumulated key finalSeen finalNames,Run names graph seen accumulated key finalSeen finalNames->
 forall before,Run names graph seen(before++accumulated)key finalSeen(before++finalNames))/\
 (forall seen accumulated keys finalSeen finalNames,Runs names graph seen accumulated keys finalSeen finalNames->
 forall before,Runs names graph seen(before++accumulated)keys finalSeen(before++finalNames)).
Proof.
 apply mutual_induction.
 - intros seen accumulated key Member before;apply hit;exact Member.
 - intros seen accumulated key node added finalSeen finalNames Missing View Direct Children IH before.
   eapply fresh;[exact Missing|exact View|exact Direct|].
   rewrite <-app_assoc;exact(IH before).
 - intros seen accumulated before;apply done.
 - intros seen accumulated key rest middleSeen middleNames finalSeen finalNames First FirstIH Rest RestIH before.
   eapply next;[exact(FirstIH before)|exact(RestIH before)].
Qed.
End AguaLHoistHandlePrefix.
Print Assumptions AguaLHoistHandlePrefix.prefix.
