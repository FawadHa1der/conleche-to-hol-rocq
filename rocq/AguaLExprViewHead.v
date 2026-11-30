(** Successful execution of the actual reader head supplies its literal
    tag-table result and masked tier/index without changing memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode AguaLExprViewCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode AguaLExprViewCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLExprViewHead.
Local Opaque U W evalBin ld64 eqb.
Theorem expr_view_head p k table tail s signal final:
 step p k(exprViewHead table tail)s=Ok(signal,final)->
 step p k tail(exprViewState table s)=Ok(signal,final).
Proof.
 unfold exprViewHead;cbn[step evalC evalCmp evalE handleTagExpr handleTierExpr handleIndexExpr bind setLoc locals heap Nat.eqb].
 unfold ldc,checked,mapResult.
 change(evalBin BAnd(evalBin BShr(locals s 0)(W 26))(W 31))with(handleTagSelector(locals s 0)).
 destruct(getZ table(U(handleTagSelector(locals s 0))))as[g|]eqn:Tag;cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
 destruct(U(W 4294967295)<?U(locals s 0));cbn[bind heap locals setLoc Nat.eqb];[discriminate|].
 destruct(negb(eqb(evalBin BAnd(evalBin BShr(locals s 0)(W 31))(W 1))(W 0)));cbn[bind heap locals setLoc Nat.eqb].
 - destruct(ld64(heap s)(tier0 1)(W 1))as[opened|error];cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
   destruct(eqb opened(W 0));cbn[bind heap locals setLoc Nat.eqb];[discriminate|].
   intro Run;unfold exprViewState,handleTagWord,getD;rewrite Tag;exact Run.
 - intro Run;unfold exprViewState,handleTagWord,getD;rewrite Tag;exact Run.
Qed.
End AguaLExprViewHead.
Print Assumptions AguaLExprViewHead.expr_view_head.
