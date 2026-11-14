(** Actual literal-call result equals the source literal matcher. The only
    input-size premise is length<2^64; every cursor word is allowed, and no
    fixed lookahead room is required. Constant-table slices are explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontMatchRange AguaLFrontSourceMatchByte
 AguaLFrontSourceMatchRange ScanTypes Scan ScanCursorLiteral.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontMatchRange AguaLFrontSourceMatchByte
 AguaLFrontSourceMatchRange ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMatchValue.
Local Opaque word byte U W B UB add eqb.
Theorem literal_source prefix suffix m table index offset :
 skipn offset(tableNaturals table)=prefix++suffix ->
 (offset+List.length prefix<=List.length table)%nat ->Forall(fun c=>c<>O)prefix ->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->Z.of_nat(List.length table)<wordModulus ->
 matchValue m table index(W(Z.of_nat offset))(W(Z.of_nat(List.length prefix)))(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))prefix 0).
Proof.
 intros Slice Bounds Nonzero InputSize TableSize.
 rewrite(match_value_range(List.length prefix))by(rewrite !word_constant_value by lia;lia).
 rewrite !add_zero.
 assert(Index:index=W(Z.of_nat(Z.to_nat(U index)))).
 { rewrite Z2Nat.id by apply(U_range index);apply U_injective;rewrite U_W,Z.mod_small by apply(U_range index);reflexivity. }
 rewrite Index at 1;rewrite(range_source prefix suffix m table(Z.to_nat(U index))offset Slice Bounds Nonzero InputSize TableSize).
 - rewrite ScanCursorLiteral.matchLit_list;cbn[skipn];reflexivity.
 - pose proof(U_range index);lia.
Qed.
Theorem literal_source_invoke prefix suffix p fuel name mtable s index offset values final :
 lookup p name=Some(exactMatch mtable) ->
 skipn offset(tableNaturals mtable)=prefix++suffix ->
 (offset+List.length prefix<=List.length mtable)%nat ->Forall(fun c=>c<>O)prefix ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->Z.of_nat(List.length mtable)<wordModulus ->
 invoke p(exec p fuel)name[index;W(Z.of_nat offset);W(Z.of_nat(List.length prefix))]s=Ok(values,final) ->
 values=[matchBoolWord(ScanCursorLiteral.matchLit(frontInput(heap s))(Z.to_nat(U index))prefix 0)] /\ final=s.
Proof.
 intros Lookup Slice Bounds Nonzero InputSize TableSize Run.
 destruct(match_result p fuel name mtable s index(W(Z.of_nat offset))(W(Z.of_nat(List.length prefix)))values final Lookup Run)
 as[Values Same];rewrite(literal_source prefix suffix)in Values by assumption;auto.
Qed.
End AguaLFrontSourceMatchValue.
Print Assumptions AguaLFrontSourceMatchValue.literal_source_invoke.
