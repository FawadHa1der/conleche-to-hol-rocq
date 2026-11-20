(** Physical representation of all expression rows by actual counts and
    concrete field readers. This contains no semantic expression oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaExprGraph AguaLArenaExprPhysical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaExprGraph AguaLArenaExprPhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprObservation.
Definition ExprRowsObserved A(rows:table A(handle ExprKind)word)c(make:A->exprNode)m t:=
 U(count(constructorSchema c)m t)=Z.of_nat(List.length(nodes rows)) /\
 forall i key,nth_error(nodes rows)(Z.to_nat(U i))=Some key->exprRecordFields c m t i=Some(make key).
Record ExprTierObserved rows m t:Prop:={
 expr_bvars:ExprRowsObserved word(bvarRows rows)CBVar NodeBvar m t;
 expr_fvars:ExprRowsObserved(word*word)(fvarRows rows)CFVar(fun key=>NodeFvar(fst key)(snd key))m t;
 expr_sorts:ExprRowsObserved word(sortRows rows)CSort NodeSort m t;
 expr_consts:ExprRowsObserved(word*word)(constRows rows)CConst(fun key=>NodeConst(fst key)(snd key))m t;
 expr_apps:ExprRowsObserved(word*word)(appRows rows)CApp(fun key=>NodeApp(fst key)(snd key))m t;
 expr_lams:ExprRowsObserved(word*word)(lamRows rows)CLam(fun key=>NodeLam(fst key)(snd key))m t;
 expr_foralls:ExprRowsObserved(word*word)(forallRows rows)CForall(fun key=>NodeForall(fst key)(snd key))m t;
 expr_lets:ExprRowsObserved(word*word*word)(letRows rows)CLet(fun key=>NodeLet(fst(fst key))(snd(fst key))(snd key))m t;
 expr_lits:ExprRowsObserved exprLiteral(litRows rows)CLit NodeLit m t;
 expr_projs:ExprRowsObserved(word*word*word)(projRows rows)CProj(fun key=>NodeProj(fst(fst key))(snd(fst key))(snd key))m t
}.
Definition ExprObserved graph m:=
 negb(eqb(readWord m(tier0 1)(W 1))(W 0))=exprScratchOpen graph /\
 ExprTierObserved(persistentExprs graph)m(W 0) /\ ExprTierObserved(scratchExprs graph)m(W 1).
End AguaLArenaExprObservation.
