(** A checked result handle and the actual shared raw-key table determine
    the physical literal value through the exact projected row index. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection
 AguaLArenaExprGraph AguaLArenaExprGraphView.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection
 AguaLArenaExprGraph AguaLArenaExprGraphView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralKeyView.
Local Opaque U W decode find.
Theorem literal_key_view graph m t tb key literal value:U t<2->U value<hmodulus->
 LiteralRawTier m t tb->litRows(exprRowsAt graph(U t))=literalProjectedRows tb->literalRawValue key=Some literal->
 find literalRawEq tb key=Some(decode value)->
 ((U t=?0)||exprScratchOpen graph)=true->exprView graph value=Some(NodeLit literal).
Proof.
 intros T Fit[Count[Capacity[_[_[Forward[Back _]]]]]]Projection Literal Found Open.
 pose proof(Back key _ Found)as Row.
 pose proof(handle_index_bound ExprKind(decode value))as Raw.
 assert(IW:U(W(index(@decode ExprKind value)))=index(@decode ExprKind value)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode ExprKind value))in Raw;unfold wordModulus;lia. }
 assert(Inside:(Z.to_nat(index(@decode ExprKind value))<List.length(nodes tb))%nat).
 { apply nth_error_Some;rewrite Row;discriminate. }
 assert(Bound:U(W(index(@decode ExprKind value)))<67108864).
 { rewrite IW;change(Z.of_nat(List.length(nodes tb))<=67108864)in Capacity.
   destruct(isWide(@decode ExprKind value))in Raw;lia. }
 assert(At:nth_error(nodes tb)(Z.to_nat(U(W(index(@decode ExprKind value)))))=Some key)
 by(now rewrite IW).
 pose proof(Forward (W(index(@decode ExprKind value))) key At)as Canonical.
 rewrite Found in Canonical.
 assert(Same:@decode ExprKind value=decode(makeHandle(constructorSchema CLit)t(W(index(@decode ExprKind value))))).
 { exact(f_equal(fun x:option(handle ExprKind)=>match x with Some h=>h|None=>decode value end)Canonical). }
 assert(NewFit:U(makeHandle(constructorSchema CLit)t(W(index(@decode ExprKind value))))<hmodulus).
 { change(U(narrowWord(W 8)t(W(index(@decode ExprKind value))))<hmodulus).
   apply narrow_word_fit;[change(8<16);reflexivity|exact T|exact Bound]. }
 assert(Value:value=makeHandle(constructorSchema CLit)t(W(index(@decode ExprKind value)))).
 { apply(decode_injective ExprKind);[exact Fit|exact NewFit|exact Same]. }
 rewrite Value;change(exprView graph(narrowWord(W 8)t(W(index(@decode ExprKind value))))=Some(NodeLit literal)).
 rewrite expr_view_narrow by assumption || reflexivity.
 change(option_map NodeLit(nth_error(nodes(litRows(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeLit literal)).
 rewrite Projection;cbn[literalProjectedRows nodes];rewrite nth_error_map,At;cbn[option_map].
 rewrite(literal_raw_meaning _ _ Literal);reflexivity.
Qed.
End AguaLArenaLiteralKeyView.
Print Assumptions AguaLArenaLiteralKeyView.literal_key_view.
