(** The actual optimized decimal boundary never retreats and never leaves
    the input. A changed result therefore supplies the source progress test. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRunFacts AguaLFrontSkipCode AguaLFrontNumEndCode.
Import ListNotations X64Words AguaL AguaLFrontEscapeRunFacts AguaLFrontSkipCode AguaLFrontNumEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumEndBounds.
Local Opaque word byte U W B UB add.
Theorem num_end_word_bounds m index:U index<U(len8 m 243) ->
 U index<=U(numEndValue m index)<=U(len8 m 243).
Proof.
 intro Inside;unfold numEndValue;destruct(U(skipValue m decimalClasses index)=?U index).
 - lia.
 - destruct((UB(getD(B 0)(bytes m 243)(U index))=?48)&&
   negb(U(skipValue m decimalClasses index)=?U(add index(W 1))));[lia|].
   unfold skipValue;assert(Test:(U index<?U(len8 m 243))=true)by(apply Z.ltb_lt;exact Inside).
   rewrite Test;apply escape_scan_bounds;lia.
Qed.
Theorem num_end_word_progress m index:U index<U(len8 m 243) ->eqb(numEndValue m index)index=false ->
 U index<U(numEndValue m index)<=U(len8 m 243).
Proof.
 intros Inside Different;pose proof(num_end_word_bounds m index Inside).
 unfold eqb in Different;apply Z.eqb_neq in Different;lia.
Qed.
End AguaLFrontNumEndBounds.
Print Assumptions AguaLFrontNumEndBounds.num_end_word_progress.
