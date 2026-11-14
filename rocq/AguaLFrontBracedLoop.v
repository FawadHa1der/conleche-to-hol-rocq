(** Termination of actual skip_braced follows from strict cursor progress,
    reserving the physical input-sized budget needed by each str_close call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontStrCloseCode
 AguaLFrontBracedCode AguaLFrontBracedBody AguaLFrontBracedProgress.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontStrCloseCode
 AguaLFrontBracedCode AguaLFrontBracedBody AguaLFrontBracedProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedLoop.
Fixpoint bracedFuel fuel s:option(signal*state):=match fuel with
 |O=>None|Datatypes.S fuel=>if U(locals s 0%nat)<?U(len8(heap s)243)then
 match bracedBodyModel s with (Normal,next)=>bracedFuel fuel next|result=>Some result end
 else Some(Normal,s)end.
Local Opaque word byte U W eqb bracedBodyModel.
Theorem braced_loop_complete p fuel closeName s:
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->
 (List.length(bytes(heap s)243)+(List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat)))+1<fuel)%nat ->
 exists q t,exec p fuel(bracedLoop closeName)s=Ok(q,t) /\bracedFuel fuel s=Some(q,t) /\heap t=heap s /\q<>Broke.
Proof.
 intro Close;revert s;induction fuel as[|fuel IH];intros s Enough;[lia|].
 change(exists q t,step p(exec p fuel)(bracedLoop closeName)s=Ok(q,t) /\
 bracedFuel(Datatypes.S fuel)s=Some(q,t) /\heap t=heap s /\q<>Broke).
 unfold bracedLoop;cbn[step evalC evalE evalCmp bind bracedFuel].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Before;cbn[bind].
 2:{ exists Normal,s;repeat split;reflexivity||discriminate. }
 apply Z.ltb_lt in Before;rewrite(braced_body_complete p fuel closeName s Close Before ltac:(lia)).
 destruct(bracedBodyModel s)as[q next]eqn:Body;cbn[bind].
 destruct(braced_body_progress s q next Before Body)as[Heap[Kind Progress]].
 destruct q.
 - destruct(Progress eq_refl)as[Advance Bound];pose proof(len8_no_larger(heap s)243)as Length.
   pose proof(U_range(locals s 0%nat))as Old;pose proof(U_range(locals next 0%nat))as Next.
   assert(OldNat:Z.of_nat(Z.to_nat(U(locals s 0%nat)))=U(locals s 0%nat))by(apply Z2Nat.id;lia).
   assert(NextNat:Z.of_nat(Z.to_nat(U(locals next 0%nat)))=U(locals next 0%nat))by(apply Z2Nat.id;lia).
   destruct(IH next ltac:(rewrite Heap;lia))as[q[last[Run[Model[Memory Signal]]]]].
   exists q,last;repeat split;assumption||congruence.
 - contradiction.
 - exists(Returned l),next;repeat split;assumption||reflexivity||discriminate.
Qed.
Theorem braced_fuel_unique fuel other s q t r last:
 bracedFuel fuel s=Some(q,t) ->bracedFuel other s=Some(r,last) ->q=r /\t=last.
Proof.
 revert other s;induction fuel as[|fuel IH];intros other s First Second;[discriminate|].
 destruct other as[|other];[discriminate|];cbn[bracedFuel]in First,Second.
 destruct(U(locals s 0%nat)<?U(len8(heap s)243));[|inversion First;inversion Second;subst;auto].
 destruct(bracedBodyModel s)as[signal next];destruct signal;
 [exact(IH other next First Second)|inversion First;inversion Second;subst;auto|inversion First;inversion Second;subst;auto].
Qed.
End AguaLFrontBracedLoop.
Print Assumptions AguaLFrontBracedLoop.braced_loop_complete.
