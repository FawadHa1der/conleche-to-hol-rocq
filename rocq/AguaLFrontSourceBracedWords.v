(** Source observations for the physical braced scanner. The depth
    decrement is justified only for a positive represented natural. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation
 AguaLFrontSourceCloseModel ScanCursorStringEnd.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation AguaLFrontSourceCloseModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBracedWords.
Local Opaque word byte U W add sub strCloseValue.
Lemma braced_close_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 strCloseValue m stringCloseClasses index=
 W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;apply(str_close_source_model(Datatypes.S(List.length(bytes m 243)))m index _ Size).
 exact(str_close_value_model[("close"%string,exactStrClose stringCloseClasses)]stringCloseClasses
 "close"%string(State m(fun _=>W 0))index eq_refl).
Qed.
Lemma natural_decrement depth:Z.of_nat(Datatypes.S depth)<wordModulus ->
 sub(W(Z.of_nat(Datatypes.S depth)))(W 1)=W(Z.of_nat depth).
Proof.
 intro Bound;apply U_injective;rewrite sub_unsigned, !word_constant_value by(unfold wordModulus in *;lia).
 rewrite Z.mod_small by lia;lia.
Qed.
End AguaLFrontSourceBracedWords.
Print Assumptions AguaLFrontSourceBracedWords.braced_close_source.
