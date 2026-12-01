(** The real handle guard after a reserved initializer call derives its
    handle-width premise directly from successful source execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLRuntimeSelectedReturn.
Import ListNotations X64Words AguaL AguaLStage AguaLRuntimeSelectedReturn.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLReservedPinCall.
Definition reservedHandleGuard slot:=guard(W 0)(Compare Ule(Const(W 4294967296))(Var slot)).
Definition reservedCheckedCall slot name args tail:=Seq(Call[slot]name args)(Seq(reservedHandleGuard slot)tail).
Theorem reserved_checked_call p k slot name args tail s actual signal final:
 evalArgs args s=Ok actual->
 step p k(reservedCheckedCall slot name args tail)s=Ok(signal,final)->
 exists values after,invoke p k name actual s=Ok(values,after)/\
 U(hd(W 0)values)<4294967296/\step p k tail(setLocs after[slot]values)=Ok(signal,final).
Proof.
 intros Args Run;unfold reservedCheckedCall in Run.
 destruct(runtime_call_sequence p k[slot]name args _ s actual signal final Args Run)as[values[after[Call Tail]]].
 cbn[reservedHandleGuard guard step evalC evalE evalCmp bind setLocs setLoc locals]in Tail.
 rewrite Nat.eqb_refl in Tail.
 change(U(W 4294967296))with 4294967296 in Tail.
 destruct(4294967296<=?U(hd(W 0)values))eqn:Fit;cbn[bind step evalE]in Tail;[discriminate|].
 apply Z.leb_gt in Fit;exists values,after;exact(conj Call(conj Fit Tail)).
Qed.
End AguaLReservedPinCall.
Print Assumptions AguaLReservedPinCall.reserved_checked_call.
