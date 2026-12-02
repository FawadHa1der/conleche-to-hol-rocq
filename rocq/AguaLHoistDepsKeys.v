(** Physical declaration metadata selects either its ordinary field group
    or the complete stored block groups. Hoist effects preserve that choice. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistOrdinaryKeys AguaLHoistBlockKeys.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistOrdinaryKeys AguaLHoistBlockKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsKeys.
Definition Selected m row groups:=
 (X64Words.eqb(readWord m(tier0 67)row)(W 6)=false/\groups=[ordinaryKeys m row])\/
 (readWord m(tier0 67)row=W 6/\
 Z.of_nat(List.length groups)=U(readWord m(tier0 67)(add row(W 3)))/\
 BlockKeys m(readWord m(tier0 67)(add row(W 2)))(W 0)groups).
Theorem word m final address:HoistFrame m final->readWord final(tier0 67)address=readWord m(tier0 67)address.
Proof. intro Frame;unfold readWord;rewrite(hoist_frame_arrays _ _ Frame(tier0 67)ltac:(cbn[arr tier0];lia)ltac:(discriminate));reflexivity. Qed.
Theorem frame m final row groups:HoistFrame m final->Selected m row groups->Selected final row groups.
Proof.
 intros Frame Choice;unfold Selected in *;rewrite !(word m final _ Frame).
 destruct Choice as[[Tag Groups]|[Tag[Length Keys]]].
 - left;split;[exact Tag|rewrite Groups;unfold ordinaryKeys;rewrite !(word m final _ Frame);reflexivity].
 - right;split;[exact Tag|split;[exact Length|exact(AguaLHoistBlockKeys.frame m final _ groups Frame(W 0)Keys)]].
Qed.
End AguaLHoistDepsKeys.
Print Assumptions AguaLHoistDepsKeys.frame.
