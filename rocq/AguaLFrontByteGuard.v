(** A guarded physical byte comparison always executes, including an
    out-of-bounds cursor that must fail before loading memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe.
Import X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontByteGuard.
Definition byteGuard slot value:=CAnd(Compare Ult(Var slot)(Len8 243))(Compare Eq(Ld8 243(Var slot))(Const value)).
Definition byteGuardValue m index value:=(U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))value.
Local Opaque word byte U W B UB eqb.
Theorem byte_guard_complete slot value s:
 evalC(byteGuard slot value)s=Ok(byteGuardValue(heap s)(locals s slot)value).
Proof.
 unfold byteGuard,byteGuardValue;cbn[evalC evalE evalCmp bind].
 destruct(U(locals s slot)<?U(len8(heap s)243))eqn:Inside;cbn[bind andb];[|reflexivity].
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s slot)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s slot))ltac:(lia))as[b Read].
 unfold ld8,getD,mapResult,checked;rewrite Read;reflexivity.
Qed.
End AguaLFrontByteGuard.
Print Assumptions AguaLFrontByteGuard.byte_guard_complete.
