(** Guarded byte and escaped-byte reads in the actual string terminator
    always execute; no speculative unguarded lookahead is introduced. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe AguaLFrontStrCloseCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseSafe.
Local Opaque word byte U W B UB add sub len8 eqb scanN.
Theorem str_close_tail_complete p k s:exists q t,step p k strCloseTailBody s=Ok(q,t).
Proof.
 unfold strCloseTailBody;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[step evalE bind];[|eauto].
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[b Read].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind step evalC evalE evalCmp setLoc locals heap Nat.eqb].
 destruct(eqb(W(UB b))(W 34));cbn[step evalArgs evalE bind setLoc locals Nat.eqb];[eauto|].
 destruct(eqb(W(UB b))(W 92));cbn[step evalArgs evalE evalBin evalC evalCmp bind setLoc locals heap Nat.eqb];[|eauto].
 destruct(U(add(locals s 0%nat)(W 1))<?U(len8(heap s)243))eqn:Ahead;
 cbn[step evalC evalE evalCmp evalBin evalArgs bind setLoc locals heap Nat.eqb];[|eauto].
 apply Z.ltb_lt in Ahead;pose proof(U_range(add(locals s 0%nat)(W 1))).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(add(locals s 0%nat)(W 1)))ltac:(lia))as[next ReadNext].
 unfold ld8,mapResult,checked;cbn[setLoc heap];rewrite ReadNext;cbn[bind].
 destruct(U(W(UB next))<?U(W 32));cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb];eauto.
Qed.
Theorem str_close_iteration_complete p k classes s:
 U(locals s 0%nat)<U(len8(heap s)243) ->
 exists q t,step p k(strCloseIteration classes)s=Ok(q,t).
Proof.
 intro Inside;unfold strCloseIteration;cbn[step evalE src8 bind].
 assert(Before:(U(locals s 0%nat)<=?U(len8(heap s)243))=true)by(apply Z.leb_le;lia).
 assert(Within:(U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply len8_no_larger).
 rewrite Before,Within;cbn[andb bind];apply str_close_tail_complete.
Qed.
End AguaLFrontStrCloseSafe.
Print Assumptions AguaLFrontStrCloseSafe.str_close_iteration_complete.
