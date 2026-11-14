(** Successful physical literal-comparison iteration.  The ROM out-of-bounds
    failure is retained: only a successful checked read supplies a byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontMatchCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontMatchCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchIteration.
Local Opaque word byte U W B UB add eqb.
Lemma match_read p k s q t :step p k matchRead s=Ok(q,t) ->
 q=Normal /\ t=setLoc s 4(matchByte(heap s)(locals s 0%nat)(locals s 3%nat)).
Proof.
 intro Run;unfold matchRead,matchByte,frontByteAt in *;cbn[step evalC evalCmp evalE evalBin bind]in Run.
 destruct(U(add(locals s 0%nat)(locals s 3%nat))<?U(len8(heap s)243));cbn[step evalE evalBin bind]in Run.
 - unfold ld8,mapResult,checked in Run.
   destruct(getZ(bytes(heap s)243)(U(add(locals s 0%nat)(locals s 3%nat))))as[value|]eqn:Read;
   cbn[bind]in Run;[|discriminate].
   unfold getD;rewrite Read;inversion Run;auto.
 - inversion Run;auto.
Qed.
Lemma match_test p k table s q t :step p k(matchTest table)s=Ok(q,t) ->
 heap t=heap s /\
 if eqb(locals s 4%nat)(matchRom table(locals s 1%nat)(locals s 3%nat))then
 q=Normal /\ t=setLoc s 3(add(locals s 3%nat)(W 1))
 else q=Returned[W 0] /\ t=s.
Proof.
 intro Run;unfold matchTest in Run;cbn[step evalC evalCmp evalE evalBin bind]in Run.
 unfold ldc,mapResult,checked in Run.
 destruct(getZ table(U(add(locals s 1%nat)(locals s 3%nat))))as[value|]eqn:Read;
 cbn[bind]in Run;[|discriminate].
 unfold matchRom,getD;rewrite Read.
 destruct(eqb(locals s 4%nat)(W(UB value)));cbn[negb step evalArgs evalE evalBin bind]in Run;
 inversion Run;subst;repeat split;reflexivity.
Qed.
Theorem match_body p k table s q t :step p k(matchBody table)s=Ok(q,t) ->
 heap t=heap s /\
 if matchEqual(heap s)table(locals s 0%nat)(locals s 1%nat)(locals s 3%nat)then
 q=Normal /\ locals t 0%nat=locals s 0%nat /\ locals t 1%nat=locals s 1%nat /\
 locals t 2%nat=locals s 2%nat /\ locals t 3%nat=add(locals s 3%nat)(W 1)
 else q=Returned[W 0].
Proof.
 intro Run;unfold matchBody in Run;cbn[step]in Run.
 destruct(step p k matchRead s)as[[r u]|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(match_read p k s r u Read)as[Signal State];subst r u;cbn[bind]in Run.
 destruct(match_test p k table _ q t Run)as[Heap Test].
 cbn[heap setLoc locals Nat.eqb]in Heap,Test;unfold matchEqual.
 split;[exact Heap|].
 destruct(eqb(matchByte(heap s)(locals s 0%nat)(locals s 3%nat))
 (matchRom table(locals s 1%nat)(locals s 3%nat))).
 - destruct Test as[Signal State];subst q t;repeat split;reflexivity.
 - exact(proj1 Test).
Qed.
End AguaLFrontMatchIteration.
Print Assumptions AguaLFrontMatchIteration.match_body.
