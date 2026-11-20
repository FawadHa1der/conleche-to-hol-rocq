(** All ten finite expression constructor tables. The handle dispatch is
    the pinned ConRon Arena Store view: only applications use wide handles.
    Literal rows carry their mathematical key; physical pool representation
    is a separate obligation, not an assumed decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable.
Import X64Words AguaLArenaHandle AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprGraph.
Inductive exprLiteral:=ExprNat(n:nat)|ExprString(text:list nat).
Inductive exprNode:=
 |NodeBvar(i:word)|NodeFvar(i ty:word)|NodeSort(u:word)|NodeConst(n us:word)
 |NodeApp(fn arg:word)|NodeLam(ty body:word)|NodeForall(ty body:word)
 |NodeLet(ty value body:word)|NodeLit(lit:exprLiteral)|NodeProj(n i value:word).
Record exprTables:=ExprTables {
 bvarRows:table word(handle ExprKind)word;
 fvarRows:table(word*word)(handle ExprKind)word;
 sortRows:table word(handle ExprKind)word;
 constRows:table(word*word)(handle ExprKind)word;
 appRows:table(word*word)(handle ExprKind)word;
 lamRows:table(word*word)(handle ExprKind)word;
 forallRows:table(word*word)(handle ExprKind)word;
 letRows:table(word*word*word)(handle ExprKind)word;
 litRows:table exprLiteral(handle ExprKind)word;
 projRows:table(word*word*word)(handle ExprKind)word
}.
Record exprGraph:=ExprGraph {
 persistentExprs:exprTables;scratchExprs:exprTables;exprScratchOpen:bool
}.
Definition exprRowsAt graph t:=if t=?0 then persistentExprs graph else scratchExprs graph.
Definition exprNarrowNodeAt rows g i:option exprNode:=
 if g=?0 then option_map NodeBvar(nth_error(nodes(bvarRows rows))i)else
 if g=?1 then option_map(fun key=>NodeFvar(fst key)(snd key))(nth_error(nodes(fvarRows rows))i)else
 if g=?2 then option_map NodeSort(nth_error(nodes(sortRows rows))i)else
 if g=?3 then option_map(fun key=>NodeConst(fst key)(snd key))(nth_error(nodes(constRows rows))i)else
 if g=?5 then option_map(fun key=>NodeLam(fst key)(snd key))(nth_error(nodes(lamRows rows))i)else
 if g=?6 then option_map(fun key=>NodeForall(fst key)(snd key))(nth_error(nodes(forallRows rows))i)else
 if g=?7 then option_map(fun key=>NodeLet(fst(fst key))(snd(fst key))(snd key))(nth_error(nodes(letRows rows))i)else
 if g=?8 then option_map NodeLit(nth_error(nodes(litRows rows))i)else
 if g=?9 then option_map(fun key=>NodeProj(fst(fst key))(snd(fst key))(snd key))(nth_error(nodes(projRows rows))i)else None.
Definition exprWideNodeAt rows i:=
 option_map(fun key=>NodeApp(fst key)(snd key))(nth_error(nodes(appRows rows))i).
Definition exprView graph h:option exprNode:=
 if U h<?hmodulus then let d:=@decode ExprKind h in
 if (tier d=?0)||exprScratchOpen graph then
 let rows:=exprRowsAt graph(tier d)in
 if isWide d then exprWideNodeAt rows(Z.to_nat(index d))else exprNarrowNodeAt rows(tag d)(Z.to_nat(index d))
 else None else None.
Definition emptyExprTables:=ExprTables
 (empty word(handle ExprKind)word)(empty(word*word)(handle ExprKind)word)
 (empty word(handle ExprKind)word)(empty(word*word)(handle ExprKind)word)
 (empty(word*word)(handle ExprKind)word)(empty(word*word)(handle ExprKind)word)
 (empty(word*word)(handle ExprKind)word)(empty(word*word*word)(handle ExprKind)word)
 (empty exprLiteral(handle ExprKind)word)(empty(word*word*word)(handle ExprKind)word).
Definition emptyExprGraph:=ExprGraph emptyExprTables emptyExprTables false.
End AguaLArenaExprGraph.
