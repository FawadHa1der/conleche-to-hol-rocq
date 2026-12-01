(** Actual target-array initialization realizes the source repeat-None
    list using the preceding allocation's exact bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistZero AguaLHoistZeroMemory AguaLHoistTargetArray.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistZero AguaLHoistZeroMemory AguaLHoistTargetArray.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistTargetZero.
Lemma repeat_slot n:forall position(slot:option nat),
 nth_error(repeat None n)position=Some slot->slot=None/\(position<n)%nat.
Proof.
 induction n as[|n IH];intros[|position]slot Found;cbn[repeat nth_error]in Found;try discriminate.
 - injection Found as Same;subst slot;split;[reflexivity|lia].
 - destruct(IH position slot Found)as[Same Inside];split;[exact Same|lia].
Qed.
Local Opaque U W readWord.
Theorem initialized n m base:
 U base+Z.of_nat n<wordModulus->
 U base+Z.of_nat n<=Z.of_nat(List.length(words m(tier0 200)))->
 TargetArray(hoistZeroMemory m base(W 0)n)base(repeat None n).
Proof.
 intros Small Room position slot Found;destruct(repeat_slot n position slot Found)as[Same Inside];subst slot.
 assert(Zero:U(W 0)=0)by(rewrite U_W;reflexivity).
 assert(Index:U(W(Z.of_nat position))=Z.of_nat position).
 { rewrite U_W;apply Z.mod_small;pose proof(U_range base);lia. }
 unfold add;rewrite Index.
 replace(U base+Z.of_nat position)with(U base+U(W 0)+Z.of_nat position)by(rewrite Zero;lia).
 rewrite hoist_zero_memory_written.
 - rewrite U_W;reflexivity.
 - rewrite Zero;lia.
 - rewrite Zero;lia.
 - lia.
Qed.
End AguaLHoistTargetZero.
Print Assumptions AguaLHoistTargetZero.initialized.
