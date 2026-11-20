(** A checked 32-bit result bound plus the actual finite word-table key
    relation determines the canonical sort view, with no hidden raw-index wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaWordFind AguaLArenaGrowHash
 AguaLArenaExprGraph AguaLArenaExprGraphView.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaWordFind AguaLArenaGrowHash
 AguaLArenaExprGraph AguaLArenaExprGraphView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortKeyView.
Local Opaque U W decode find.
Theorem sort_key_view graph m t key value:U t<2->U value<hmodulus->
 WordTier word ExprKind(constructorSchema CSort)fnvWord m t(sortRows(exprRowsAt graph(U t)))->
 find eqb(sortRows(exprRowsAt graph(U t)))key=Some(decode value)->
 ((U t=?0)||exprScratchOpen graph)=true->exprView graph value=Some(NodeSort key).
Proof.
 intros T Fit[Count[Capacity[_[_[Forward[Back _]]]]]]Found Open.
 pose proof(Back key _ Found)as Row.
 pose proof(handle_index_bound ExprKind(decode value))as Raw.
 assert(IW:U(W(index(@decode ExprKind value)))=index(@decode ExprKind value)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode ExprKind value))in Raw;unfold wordModulus;lia. }
 assert(Inside:(Z.to_nat(index(@decode ExprKind value))<List.length(nodes(sortRows(exprRowsAt graph(U t)))))%nat).
 { apply nth_error_Some;rewrite Row;discriminate. }
 assert(Bound:U(W(index(@decode ExprKind value)))<67108864).
 { rewrite IW;change(Z.of_nat(List.length(nodes(sortRows(exprRowsAt graph(U t)))))<=67108864)in Capacity.
   destruct(isWide(@decode ExprKind value))in Raw;lia. }
 assert(At:nth_error(nodes(sortRows(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value)))))=Some key)
 by(now rewrite IW).
 pose proof(Forward (W(index(@decode ExprKind value))) key At)as Canonical.
 rewrite Found in Canonical.
 assert(Same:@decode ExprKind value=decode(makeHandle(constructorSchema CSort)t(W(index(@decode ExprKind value))))).
 { exact(f_equal(fun x:option(handle ExprKind)=>match x with Some h=>h|None=>decode value end)Canonical). }
 assert(NewFit:U(makeHandle(constructorSchema CSort)t(W(index(@decode ExprKind value))))<hmodulus).
 { change(U(narrowWord(W 2)t(W(index(@decode ExprKind value))))<hmodulus).
   apply narrow_word_fit;[change(2<16);reflexivity|exact T|exact Bound]. }
 assert(Value:value=makeHandle(constructorSchema CSort)t(W(index(@decode ExprKind value)))).
 { apply(decode_injective ExprKind);[exact Fit|exact NewFit|exact Same]. }
 rewrite Value;change(exprView graph(narrowWord(W 2)t(W(index(@decode ExprKind value))))=Some(NodeSort key)).
 rewrite expr_view_narrow by assumption || reflexivity.
 change(option_map NodeSort(nth_error(nodes(sortRows(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeSort key)).
 now rewrite At.
Qed.
End AguaLArenaSortKeyView.
Print Assumptions AguaLArenaSortKeyView.sort_key_view.
