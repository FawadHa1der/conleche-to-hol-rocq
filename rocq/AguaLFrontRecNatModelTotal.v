(** The canonical physical payload result is defined on every input.
    Its pure loop budget follows the same strict cursor progress as the
    actual execution proof, and exposes exact result bounds to callers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontRecNatCode
 AguaLFrontRecNatBody AguaLFrontRecNatLoop AguaLFrontRecNatInvocation AguaLFrontRecNatBounds.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontRecNatCode
 AguaLFrontRecNatBody AguaLFrontRecNatLoop AguaLFrontRecNatInvocation AguaLFrontRecNatBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatModelTotal.
Local Opaque word byte U W add recNatBodyModel.
Theorem rec_nat_model_complete fuel s:
 (List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat))<fuel)%nat ->
 exists values t,recNatFuel fuel s=Some(values,t).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Enough;[lia|].
 cbn[recNatFuel];destruct(recNatBodyModel s)as[q next]eqn:Body.
 destruct(rec_nat_body_progress s q next Body)as[Heap[Kind Progress]].
 destruct q;[|contradiction|eauto].
 destruct(Progress eq_refl)as[Inside Advance];pose proof(len8_no_larger(heap s)243)as Length.
 pose proof(U_range(locals s 0%nat))as Old;pose proof(U_range(locals next 0%nat))as Next.
 assert(OldNat:Z.of_nat(Z.to_nat(U(locals s 0%nat)))=U(locals s 0%nat))by(apply Z2Nat.id;lia).
 assert(NextNat:Z.of_nat(Z.to_nat(U(locals next 0%nat)))=U(locals next 0%nat))by(apply Z2Nat.id;lia).
 apply IH;rewrite Heap;lia.
Qed.
Theorem rec_nat_value_model m origin:exists last,
 recNatFuel(5+2*List.length(bytes m 243))(recNatInitial m origin)=Some(recNatValue m origin,last).
Proof.
 destruct(rec_nat_model_complete(5+2*List.length(bytes m 243))(recNatInitial m origin)
 ltac:(cbn[recNatInitial setLoc heap];lia))as[values[last Run]].
 unfold recNatValue;rewrite Run;eauto.
Qed.
Theorem rec_nat_value_bounds m origin:
 List.length(recNatValue m origin)=3%nat /\(hd(W 0)(recNatValue m origin)<>W 0 ->
 U(add origin(W 1))<U(hd(W 0)(recNatValue m origin))<=U(len8 m 243)).
Proof.
 destruct(rec_nat_value_model m origin)as[last Run].
 destruct(rec_nat_fuel_bounds _ _ _ _ Run)as[Heap[Count Bounds]];split;[exact Count|exact Bounds].
Qed.
End AguaLFrontRecNatModelTotal.
Print Assumptions AguaLFrontRecNatModelTotal.rec_nat_value_bounds.
