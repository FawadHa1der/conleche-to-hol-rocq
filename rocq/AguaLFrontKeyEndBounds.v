(** A nonzero key_end result establishes the exact interval required by
    key_at, including its first byte and modular key-length subtraction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontEscapeRun
 AguaLFrontEscapeRunFacts AguaLFrontKeyEndCode.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontEscapeRun
 AguaLFrontEscapeRunFacts AguaLFrontKeyEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyEndBounds.
Local Opaque word byte U W B UB add sub.
Theorem key_end_nonzero m index:keyEndValue m index<>W 0 ->
 U index<=U(keyEndValue m index)<U(len8 m 243).
Proof.
 unfold keyEndValue;destruct(U(len8 m 243)<=?U index)eqn:Outside;[congruence|].
 destruct(U(escapeScan m keyClasses(len8 m 243)index)<?U(len8 m 243))eqn:Inside;[|congruence].
 destruct(UB(getD(B 0)(bytes m 243)(U(escapeScan m keyClasses(len8 m 243)index)))=?34);[|congruence].
 intro Nonzero;apply Z.leb_gt in Outside;apply Z.ltb_lt in Inside.
 pose proof(escape_scan_bounds m keyClasses(len8 m 243)index ltac:(lia));lia.
Qed.
Theorem key_end_classifier_bounds m origin:
 U origin<U(len8 m 243) ->keyEndValue m(add origin(W 1))<>W 0 ->
 U origin+1<Z.of_nat(List.length(bytes m 243)) /\
 U origin+U(sub(keyEndValue m(add origin(W 1)))(add origin(W 1)))<Z.of_nat(List.length(bytes m 243)).
Proof.
 intros Inside Nonzero;pose proof(key_end_nonzero m(add origin(W 1))Nonzero)as Bounds.
 pose proof(len8_no_larger m 243);pose proof(U_range origin);pose proof(U_range(len8 m 243)).
 assert(Next:U(add origin(W 1))=U origin+1).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;lia. }
 rewrite Next in Bounds;split;[lia|].
 rewrite sub_unsigned,Next;rewrite Z.mod_small;lia.
Qed.
End AguaLFrontKeyEndBounds.
Print Assumptions AguaLFrontKeyEndBounds.key_end_classifier_bounds.
