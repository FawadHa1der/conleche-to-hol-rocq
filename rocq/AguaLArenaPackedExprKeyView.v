(** A checked 32-bit result bound plus the actual finite word-table key
    relation determines the canonical packed-pair expression view, with no hidden raw-index wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaGrowHash
 AguaLArenaExprGraph AguaLArenaExprGraphView AguaLArenaExprPackedUpdate.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaGrowHash
 AguaLArenaExprGraph AguaLArenaExprGraphView AguaLArenaExprPackedUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedExprKeyView.
Local Opaque U W decode find.
Theorem packed_expr_key_view k graph m t key value:U t<2->U value<hmodulus->
 PairTier word ExprKind(constructorSchema(packedExprConstructor k))(packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair m t(packedExprRows k(exprRowsAt graph(U t)))->
 find pairEq(packedExprRows k(exprRowsAt graph(U t)))key=Some(decode value)->
 ((U t=?0)||exprScratchOpen graph)=true->exprView graph value=Some(packedExprNode k(fst key)(snd key)).
Proof.
 intros T Fit[Count[Capacity[_[_[Forward[Back _]]]]]]Found Open.
 pose proof(Back key _ Found)as Row.
 pose proof(handle_index_bound ExprKind(decode value))as Raw.
 assert(IW:U(W(index(@decode ExprKind value)))=index(@decode ExprKind value)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode ExprKind value))in Raw;unfold wordModulus;lia. }
 assert(Inside:(Z.to_nat(index(@decode ExprKind value))<List.length(nodes(packedExprRows k(exprRowsAt graph(U t)))))%nat).
 { apply nth_error_Some;rewrite Row;discriminate. }
 assert(Bound:U(W(index(@decode ExprKind value)))<nodeCapacity(constructorSchema(packedExprConstructor k))).
 { rewrite IW;destruct k.
   - change(Z.of_nat(List.length(nodes(appRows(exprRowsAt graph(U t)))))<=1073741824)in Capacity.
     change(index(@decode ExprKind value)<1073741824);cbn[packedExprRows]in Inside;destruct(isWide(@decode ExprKind value))in Raw;lia.
   - change(Z.of_nat(List.length(nodes(lamRows(exprRowsAt graph(U t)))))<=67108864)in Capacity.
     change(index(@decode ExprKind value)<67108864);cbn[packedExprRows]in Inside;destruct(isWide(@decode ExprKind value))in Raw;lia.
   - change(Z.of_nat(List.length(nodes(forallRows(exprRowsAt graph(U t)))))<=67108864)in Capacity.
     change(index(@decode ExprKind value)<67108864);cbn[packedExprRows]in Inside;destruct(isWide(@decode ExprKind value))in Raw;lia. }

 assert(At:nth_error(nodes(packedExprRows k(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value)))))=Some key)
 by(now rewrite IW).
 pose proof(Forward (W(index(@decode ExprKind value))) key At)as Canonical.
 rewrite Found in Canonical.
 assert(Same:@decode ExprKind value=decode(makeHandle(constructorSchema(packedExprConstructor k))t(W(index(@decode ExprKind value))))).
 { exact(f_equal(fun x:option(handle ExprKind)=>match x with Some h=>h|None=>decode value end)Canonical). }
 assert(NewFit:U(makeHandle(constructorSchema(packedExprConstructor k))t(W(index(@decode ExprKind value))))<hmodulus).
 { destruct k.
   - change(U(wideWord t(W(index(@decode ExprKind value))))<hmodulus);apply wide_word_fit;[exact T|exact Bound].
   - change(U(narrowWord(W 5)t(W(index(@decode ExprKind value))))<hmodulus);apply narrow_word_fit;[change(5<16);reflexivity|exact T|exact Bound].
   - change(U(narrowWord(W 6)t(W(index(@decode ExprKind value))))<hmodulus);apply narrow_word_fit;[change(6<16);reflexivity|exact T|exact Bound]. }
 assert(Value:value=makeHandle(constructorSchema(packedExprConstructor k))t(W(index(@decode ExprKind value)))).
 { apply(decode_injective ExprKind);[exact Fit|exact NewFit|exact Same]. }
 rewrite Value;destruct k.
 - change(exprView graph(wideWord t(W(index(@decode ExprKind value))))=Some(NodeApp(fst key)(snd key))).
   rewrite expr_view_wide by assumption.
   unfold exprWideNodeAt;cbn[packedExprRows]in At;rewrite At;reflexivity.
 - change(exprView graph(narrowWord(W 5)t(W(index(@decode ExprKind value))))=Some(NodeLam(fst key)(snd key))).
   rewrite expr_view_narrow by assumption || reflexivity.
   change(option_map(fun pair=>NodeLam(fst pair)(snd pair))(nth_error(nodes(packedExprRows PLam(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeLam(fst key)(snd key))).
   rewrite At;reflexivity.
 - change(exprView graph(narrowWord(W 6)t(W(index(@decode ExprKind value))))=Some(NodeForall(fst key)(snd key))).
   rewrite expr_view_narrow by assumption || reflexivity.
   change(option_map(fun pair=>NodeForall(fst pair)(snd pair))(nth_error(nodes(packedExprRows PForall(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeForall(fst key)(snd key))).
   rewrite At;reflexivity.
Qed.
End AguaLArenaPackedExprKeyView.
Print Assumptions AguaLArenaPackedExprKeyView.packed_expr_key_view.
