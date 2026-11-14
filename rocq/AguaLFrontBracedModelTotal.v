(** The physical braced scanner has a defined result on every finite input.
    Only cursor progress is used here; the depth counter keeps its exact
    modular word semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontBracedCode
 AguaLFrontBracedProgress AguaLFrontBracedLoop AguaLFrontBracedInvocation AguaLFrontBracedBounds.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontBracedCode
 AguaLFrontBracedProgress AguaLFrontBracedLoop AguaLFrontBracedInvocation AguaLFrontBracedBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedModelTotal.
Local Opaque word byte U W add bracedBodyModel.
Theorem braced_model_complete fuel s:
 (List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat))<fuel)%nat ->
 exists q t,bracedFuel fuel s=Some(q,t).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Enough;[lia|].
 cbn[bracedFuel];destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Before;[|eauto].
 apply Z.ltb_lt in Before;destruct(bracedBodyModel s)as[q next]eqn:Body.
 destruct(braced_body_progress s q next Before Body)as[Heap[Kind Progress]].
 destruct q;[|contradiction|eauto].
 destruct(Progress eq_refl)as[Advance Bound];pose proof(len8_no_larger(heap s)243)as Length.
 pose proof(U_range(locals s 0%nat))as Old;pose proof(U_range(locals next 0%nat))as Next.
 assert(OldNat:Z.of_nat(Z.to_nat(U(locals s 0%nat)))=U(locals s 0%nat))by(apply Z2Nat.id;lia).
 assert(NextNat:Z.of_nat(Z.to_nat(U(locals next 0%nat)))=U(locals next 0%nat))by(apply Z2Nat.id;lia).
 apply IH;rewrite Heap;lia.
Qed.
Theorem braced_value_model m index depth:exists q last,
 bracedFuel(2+2*List.length(bytes m 243))(State m(localsInit[index;depth]))=Some(q,last) /\
 bracedValue m index depth=bracedOutput q.
Proof.
 destruct(braced_model_complete(2+2*List.length(bytes m 243))(State m(localsInit[index;depth]))
 ltac:(cbn[heap];lia))as[q[last Run]].
 exists q,last;split;[exact Run|unfold bracedValue;rewrite Run;reflexivity].
Qed.
Theorem braced_value_bounds m index depth:
 List.length(bracedValue m index depth)=1%nat /\(hd(W 0)(bracedValue m index depth)<>W 0 ->
 U index<U(hd(W 0)(bracedValue m index depth))<=U(len8 m 243)).
Proof.
 destruct(braced_value_model m index depth)as[q[last[Run Value]]].
 destruct(braced_fuel_bounds _ _ _ _ Run)as[Heap[Kind[Count Bounds]]].
 rewrite Value;split;[exact Count|exact Bounds].
Qed.
End AguaLFrontBracedModelTotal.
Print Assumptions AguaLFrontBracedModelTotal.braced_value_bounds.
