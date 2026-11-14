(** Finite execution of the actual payload-reader loop, measured by the
    remaining physical input while reserving enough depth for read_nat. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatBody.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatLoop.
Fixpoint recNatFuel fuel s:option(list word*state):=match fuel with
 |O=>None|Datatypes.S fuel=>match recNatBodyModel s with
 |(Normal,next)=>recNatFuel fuel next|(Returned values,last)=>Some(values,last)|_=>None end end.
Local Opaque word byte U W eqb recNatBodyModel.
Theorem rec_nat_loop_complete p fuel numName digitsName readName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p readName=Some exactReadNat ->
 (List.length(bytes(heap s)243)+(List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat)))+4<fuel)%nat ->
 exists values t,exec p fuel(recNatLoop numName readName)s=Ok(Returned values,t) /\
 recNatFuel fuel s=Some(values,t) /\heap t=heap s.
Proof.
 intros Number Digits Read;revert s;induction fuel as[|fuel IH];intros s Enough;[lia|].
 destruct fuel as[|[|fuel]];try lia.
 pose proof(rec_nat_body_complete p fuel numName digitsName readName s Number Digits Read ltac:(lia))as Body.
 destruct(recNatBodyModel s)as[q t]eqn:Model.
 destruct(rec_nat_body_progress s q t Model)as[Heap[Kind Progress]].
 change(exists values last,step p(exec p(Datatypes.S(Datatypes.S fuel)))(recNatLoop numName readName)s=
 Ok(Returned values,last) /\recNatFuel(Datatypes.S(Datatypes.S(Datatypes.S fuel)))s=Some(values,last) /\heap last=heap s).
 unfold recNatLoop;cbn[step evalC evalE evalCmp bind];rewrite eqb_refl;cbn[bind];rewrite Body;cbn[bind recNatFuel];rewrite Model.
 destruct q.
 - destruct(Progress eq_refl)as[Inside Advance];pose proof(len8_no_larger(heap s)243)as Length.
   pose proof(U_range(locals s 0%nat))as Old;pose proof(U_range(locals t 0%nat))as Next.
   assert(OldNat:Z.of_nat(Z.to_nat(U(locals s 0%nat)))=U(locals s 0%nat))by(apply Z2Nat.id;lia).
   assert(NextNat:Z.of_nat(Z.to_nat(U(locals t 0%nat)))=U(locals t 0%nat))by(apply Z2Nat.id;lia).
   destruct(IH t ltac:(rewrite Heap;lia))as[values[last[Run[Result Memory]]]].
   exists values,last;repeat split;assumption||congruence.
 - contradiction.
 - exists l,t;repeat split;assumption||reflexivity.
Qed.
Theorem rec_nat_fuel_unique fuel other s values t more last:
 recNatFuel fuel s=Some(values,t) ->recNatFuel other s=Some(more,last) ->values=more /\t=last.
Proof.
 revert other s;induction fuel as[|fuel IH];intros other s First Second;[discriminate|].
 destruct other as[|other];[discriminate|];cbn[recNatFuel]in First,Second.
 destruct(recNatBodyModel s)as[q next];destruct q;try discriminate.
 - exact(IH other next First Second).
 - inversion First;inversion Second;subst;auto.
Qed.
End AguaLFrontRecNatLoop.
Print Assumptions AguaLFrontRecNatLoop.rec_nat_loop_complete.
