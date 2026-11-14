(** Finite execution exists for read_nat's real scalar loop; the cursor
    advances without wrapping until it reaches the bounded endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL
 AguaLFrontReadNatCode AguaLFrontReadNatScalar AguaLFrontReadNatSafe AguaLFrontReadNatTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatScalar AguaLFrontReadNatSafe AguaLFrontReadNatTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatLoopComplete.
Local Opaque word byte U W B UB add sub mul evalBin decimalStep.
Theorem scalar_loop_exists p fuel s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))<fuel)%nat ->
 exists q t,exec p fuel readNatLoop s=Ok(q,t).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Size Enough;[lia|].
 change(exists q t,step p(exec p fuel)readNatLoop s=Ok(q,t)).
 unfold readNatLoop;cbn[step evalC evalE evalCmp bind].
 rewrite X64Words.eqb_refl;cbn[bind].
 rewrite scalar_body_complete by exact Size;unfold scalarBodyResult.
 destruct(U(locals s 1%nat)<=?U(locals s 0%nat))eqn:Done;cbn[bind];[eauto|].
 apply IH;cbn[setLoc locals heap Nat.eqb];[exact Size|].
 apply Z.leb_gt in Done;rewrite(scalar_increment _ _ Done).
 assert(Difference:Z.of_nat(Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat)))=
  U(locals s 1%nat)-U(locals s 0%nat))by(rewrite Z2Nat.id;lia).
 assert(Next:Z.of_nat(Z.to_nat(U(locals s 1%nat)-(U(locals s 0%nat)+1)))=
  U(locals s 1%nat)-(U(locals s 0%nat)+1))by(rewrite Z2Nat.id;lia).
 lia.
Qed.
Theorem scalar_loop_complete p fuel s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))<fuel)%nat ->
 exists value t,exec p fuel readNatLoop s=Ok(Returned[value],t) /\
 readScalar fuel(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat)=Some value /\
 heap t=heap s.
Proof.
 intros Size Enough;destruct(scalar_loop_exists p fuel s Size Enough)as[q[t Run]].
 destruct(read_nat_scalar p fuel s q t Run)as[value[Model[Signal[Heap End]]]].
 subst q;exists value,t;auto.
Qed.
End AguaLFrontReadNatLoopComplete.
Print Assumptions AguaLFrontReadNatLoopComplete.scalar_loop_complete.
