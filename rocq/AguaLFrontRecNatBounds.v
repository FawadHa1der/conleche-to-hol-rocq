(** Every numeric-list payload result has three words. A nonzero result
    ends strictly beyond the initial loop cursor and within physical input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontNumEndCode AguaLFrontRecNatCode
 AguaLFrontRecNatNumber AguaLFrontRecNatBody AguaLFrontRecNatLoop.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontRecNatCode
 AguaLFrontRecNatNumber AguaLFrontRecNatBody AguaLFrontRecNatLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatBounds.
Local Opaque word byte U W B UB eqb add.
Lemma rec_nat_number_return s values t:recNatNumberModel s=(Returned values,t) ->values=[W 0;W 0;W 0].
Proof.
 unfold recNatNumberModel;destruct(U(AguaLFrontNumEndCode.numEndValue(heap s)(locals s 0%nat))<=?U(locals s 0%nat));
 intro Run;inversion Run;reflexivity.
Qed.
Theorem rec_nat_body_bounds s values t:recNatBodyModel s=(Returned values,t) ->
 List.length values=3%nat /\(hd(W 0)values<>W 0 ->
 U(locals s 0%nat)<U(hd(W 0)values)<=U(len8(heap s)243)).
Proof.
 unfold recNatBodyModel;destruct(U(len8(heap s)243)<=?U(locals s 0%nat))eqn:Outside.
 - intro Run;inversion Run;subst;split;[reflexivity|intro;contradiction].
 - apply Z.leb_gt in Outside;set(c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
   destruct(eqb c(W 93)).
   + intro Run;inversion Run;subst;split;[reflexivity|intro;cbn[hd]].
     rewrite add_unsigned;change(U(W 1))with 1;pose proof(U_range(locals s 0%nat));pose proof(U_range(len8(heap s)243)).
     rewrite Z.mod_small by lia;lia.
   + destruct((U(W 48)<=?U c)&&(U c<=?U(W 57)));[|discriminate].
     intro Run;apply rec_nat_number_return in Run;subst;split;[reflexivity|intro;contradiction].
Qed.
Theorem rec_nat_fuel_bounds fuel s values t:recNatFuel fuel s=Some(values,t) ->
 heap t=heap s /\List.length values=3%nat /\(hd(W 0)values<>W 0 ->
 U(locals s 0%nat)<U(hd(W 0)values)<=U(len8(heap s)243)).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Run;[discriminate|].
 cbn[recNatFuel]in Run;destruct(recNatBodyModel s)as[q next]eqn:Body.
 destruct(rec_nat_body_progress s q next Body)as[Heap[Kind Progress]].
 destruct q;[|discriminate|].
 - destruct(IH next Run)as[Memory[Count End]];split;[congruence|split;[exact Count|]].
   intro Nonzero;destruct(Progress eq_refl);specialize(End Nonzero);rewrite Heap in End;lia.
 - inversion Run;subst;destruct(rec_nat_body_bounds s values t Body)as[Count End];auto.
Qed.
End AguaLFrontRecNatBounds.
Print Assumptions AguaLFrontRecNatBounds.rec_nat_fuel_bounds.
