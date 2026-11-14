(** Actual literal matcher iterations complete when the checked ROM byte
    lies in the supplied table. Guarded input reads require no extra room. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontByteIn AguaLFrontMatchCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontByteIn AguaLFrontMatchCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchSafe.
Lemma len8_no_larger m a:U(len8 m a)<=Z.of_nat(List.length(bytes m a)).
Proof. unfold len8;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. Qed.
Lemma match_rom_bound(table:list byte) offset count cursor:
 U offset+U count<=Z.of_nat(List.length table) ->U cursor<U count ->
 0<=U(add offset cursor)<Z.of_nat(List.length table).
Proof.
 intros Size Before;pose proof(U_range offset);pose proof(U_range cursor);pose proof(U_range(add offset cursor))as Range;rewrite add_unsigned in Range.
 rewrite add_unsigned;pose proof(Z.mod_le(U offset+U cursor)wordModulus ltac:(lia)ltac:(unfold wordModulus;lia));lia.
Qed.
Theorem match_read_complete p k s:step p k matchRead s=
 Ok(Normal,setLoc s 4(matchByte(heap s)(locals s 0%nat)(locals s 3%nat))).
Proof.
 unfold matchRead,matchByte,frontByteAt;cbn[step evalC evalCmp evalE evalBin bind].
 destruct(U(add(locals s 0%nat)(locals s 3%nat))<?U(len8(heap s)243))eqn:Inside;
 cbn[step evalE evalBin bind];[|reflexivity].
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(add(locals s 0%nat)(locals s 3%nat))).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(add(locals s 0%nat)(locals s 3%nat)))ltac:(lia))as[value Read].
 unfold ld8,mapResult,checked,getD;rewrite Read;reflexivity.
Qed.
Theorem match_test_complete p k table s:
 0<=U(add(locals s 1%nat)(locals s 3%nat))<Z.of_nat(List.length table) ->
 step p k(matchTest table)s=
 if eqb(locals s 4%nat)(matchRom table(locals s 1%nat)(locals s 3%nat))then
 Ok(Normal,setLoc s 3(add(locals s 3%nat)(W 1)))else Ok(Returned[W 0],s).
Proof.
 intro Bound;destruct(@getZ_exists_bound _ table(U(add(locals s 1%nat)(locals s 3%nat)))Bound)as[value Read].
 unfold matchTest,matchRom;cbn[step evalC evalCmp evalE evalBin bind].
 unfold ldc,mapResult,checked,getD;rewrite Read;cbn[bind].
 destruct(eqb(locals s 4%nat)(W(UB value)));reflexivity.
Qed.
Definition matchBodyResult table s:=
 let ready:=setLoc s 4(matchByte(heap s)(locals s 0%nat)(locals s 3%nat))in
 if matchEqual(heap s)table(locals s 0%nat)(locals s 1%nat)(locals s 3%nat)then
 (Normal,setLoc ready 3(add(locals s 3%nat)(W 1)))else(Returned[W 0],ready).
Local Opaque word byte U W B UB add eqb matchByte matchRom.
Theorem match_body_complete p k table s:
 0<=U(add(locals s 1%nat)(locals s 3%nat))<Z.of_nat(List.length table) ->
 step p k(matchBody table)s=Ok(matchBodyResult table s).
Proof.
 intro Bound;unfold matchBody;cbn[step];rewrite match_read_complete;cbn[bind].
 rewrite match_test_complete by exact Bound;unfold matchBodyResult,matchEqual.
 cbn[setLoc locals heap Nat.eqb];destruct(eqb(matchByte(heap s)(locals s 0%nat)(locals s 3%nat))
  (matchRom table(locals s 1%nat)(locals s 3%nat)));reflexivity.
Qed.
End AguaLFrontMatchSafe.
Print Assumptions AguaLFrontMatchSafe.match_body_complete.
