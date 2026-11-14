(** Existence of execution for the actual literal matcher. The decreasing
    measure is the unsigned remaining comparison count, and every reached
    ROM read is justified by the supplied table extent. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchSafe
 AguaLFrontMatchTotal.
Import ListNotations X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchSafe
 AguaLFrontMatchTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchComplete.
Local Opaque word byte U W B UB add eqb matchByte matchRom.
Theorem match_loop_complete p fuel table s:
 U(locals s 1%nat)+U(locals s 2%nat)<=Z.of_nat(List.length table) ->
 (Z.to_nat(U(locals s 2%nat))-Z.to_nat(U(locals s 3%nat))<fuel)%nat ->
 exists q t,exec p fuel(matchLoop table)s=Ok(q,t).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Size Enough;[lia|].
 change(exists q t,step p(exec p fuel)(matchLoop table)s=Ok(q,t)).
 unfold matchLoop;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 3%nat)<?U(locals s 2%nat))eqn:Inside;cbn[bind];[|eauto].
 rewrite match_body_complete by(apply match_rom_bound with(count:=locals s 2%nat);[exact Size|apply Z.ltb_lt;exact Inside]).
 unfold matchBodyResult;destruct(matchEqual(heap s)table(locals s 0%nat)(locals s 1%nat)(locals s 3%nat));cbn[bind];[|eauto].
 apply IH;cbn[setLoc locals Nat.eqb];[exact Size|].
 apply Z.ltb_lt in Inside;rewrite(match_cursor_next _ _ Inside).
 rewrite Z2Nat.inj_add by(pose proof(U_range(locals s 3%nat));lia);cbn[Z.to_nat].
 pose proof(U_range(locals s 2%nat));pose proof(U_range(locals s 3%nat));lia.
Qed.
End AguaLFrontMatchComplete.
Print Assumptions AguaLFrontMatchComplete.match_loop_complete.
