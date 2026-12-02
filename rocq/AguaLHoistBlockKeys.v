(** Each pointer-vector entry supplies one complete member expression
    group. Hoist changes preserve every remaining group and pointer. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistFrame AguaLHoistBlockCode AguaLHoistMemberKeys.
Import ListNotations X64Words AguaL AguaLHoistFrame AguaLHoistBlockCode AguaLHoistMemberKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockKeys.
Fixpoint BlockKeys m base cursor groups:=match groups with
 |[]=>True
 |keys::rest=>MemberKeys m(blockPointer m base cursor)keys/\BlockKeys m base(add cursor(W 1))rest end.
Theorem frame m final base groups:HoistFrame m final->forall cursor,BlockKeys m base cursor groups->BlockKeys final base cursor groups.
Proof.
 intros Frame;induction groups as[|keys groups IH];intros cursor Keys;[exact I|].
 destruct Keys as[Head Tail];split;[|apply IH;exact Tail].
 unfold blockPointer;rewrite(AguaLHoistMemberKeys.read m final _ Frame).
 apply(AguaLHoistMemberKeys.frame m final _ keys Frame);exact Head.
Qed.
End AguaLHoistBlockKeys.
Print Assumptions AguaLHoistBlockKeys.frame.
