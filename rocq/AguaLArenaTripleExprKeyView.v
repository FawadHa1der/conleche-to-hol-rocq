(** A real table key and the source result-width guard determine the exact
    let/projection handle and its canonical expression view. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph AguaLArenaExprGraphView AguaLArenaTripleExprLayout.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph AguaLArenaExprGraphView AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleExprKeyView.
Local Opaque U W decode find.
Theorem triple_expr_key_view kind graph m t key value:U t<2->U value<hmodulus->
 TripleTier kind m t(tripleExprRows kind(exprRowsAt graph(U t)))->
 find tripleEq(tripleExprRows kind(exprRowsAt graph(U t)))key=Some(decode value)->
 ((U t=?0)||exprScratchOpen graph)=true->exprView graph value=Some(tripleExprNode kind(fst(fst key))(snd(fst key))(snd key)).
Proof.
 intros T Fit[Count[Capacity[_[_[Forward[Back _]]]]]]Found Open.
 pose proof(Back key _ Found)as Row;pose proof(handle_index_bound ExprKind(decode value))as Raw.
 assert(IW:U(W(index(@decode ExprKind value)))=index(@decode ExprKind value)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode ExprKind value))in Raw;unfold wordModulus;lia. }
 assert(Inside:(Z.to_nat(index(@decode ExprKind value))<List.length(nodes(tripleExprRows kind(exprRowsAt graph(U t)))))%nat).
 { apply nth_error_Some;rewrite Row;discriminate. }
 assert(Bound:U(W(index(@decode ExprKind value)))<nodeCapacity(constructorSchema(tripleExprConstructor kind))).
 { rewrite IW.
 assert(Cap:nodeCapacity(constructorSchema(tripleExprConstructor kind))=67108864)by(destruct kind;reflexivity).
 rewrite Cap in Capacity|-*;lia. }
 assert(At:nth_error(nodes(tripleExprRows kind(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value)))))=Some key)by(now rewrite IW).
 pose proof(Forward(W(index(@decode ExprKind value)))key At)as Canonical;rewrite Found in Canonical.
 assert(Same:@decode ExprKind value=decode(makeHandle(constructorSchema(tripleExprConstructor kind))t(W(index(@decode ExprKind value))))).
 { exact(f_equal(fun x:option(handle ExprKind)=>match x with Some h=>h|None=>decode value end)Canonical). }
 assert(NewFit:U(makeHandle(constructorSchema(tripleExprConstructor kind))t(W(index(@decode ExprKind value))))<hmodulus).
 { destruct kind.
   - change(U(narrowWord(W 7)t(W(index(@decode ExprKind value))))<hmodulus);apply narrow_word_fit;[change(7<16);reflexivity|exact T|exact Bound].
   - change(U(narrowWord(W 9)t(W(index(@decode ExprKind value))))<hmodulus);apply narrow_word_fit;[change(9<16);reflexivity|exact T|exact Bound]. }
 assert(Value:value=makeHandle(constructorSchema(tripleExprConstructor kind))t(W(index(@decode ExprKind value)))).
 { apply(decode_injective ExprKind);[exact Fit|exact NewFit|exact Same]. }
 rewrite Value;destruct kind.
 - change(exprView graph(narrowWord(W 7)t(W(index(@decode ExprKind value))))=Some(NodeLet(fst(fst key))(snd(fst key))(snd key))).
   rewrite expr_view_narrow by assumption||reflexivity.
   change(option_map(fun row=>NodeLet(fst(fst row))(snd(fst row))(snd row))(nth_error(nodes(tripleExprRows TLet(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeLet(fst(fst key))(snd(fst key))(snd key))).
   rewrite At;reflexivity.
 - change(exprView graph(narrowWord(W 9)t(W(index(@decode ExprKind value))))=Some(NodeProj(fst(fst key))(snd(fst key))(snd key))).
   rewrite expr_view_narrow by assumption||reflexivity.
   change(option_map(fun row=>NodeProj(fst(fst row))(snd(fst row))(snd row))(nth_error(nodes(tripleExprRows TProj(exprRowsAt graph(U t))))(Z.to_nat(U(W(index(@decode ExprKind value))))))=Some(NodeProj(fst(fst key))(snd(fst key))(snd key))).
   rewrite At;reflexivity.
Qed.
End AguaLArenaTripleExprKeyView.
Print Assumptions AguaLArenaTripleExprKeyView.triple_expr_key_view.
