(** The original name-reader head computes its literal tag, tier, and index
    and leaves the heap unchanged before the recursor-component checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode AguaLExprViewCode AguaLNameRecPrefixCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode AguaLExprViewCode AguaLNameRecPrefixCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecHead.
Local Opaque U W evalBin ld64 eqb.
Theorem name_rec_head p k table tail s signal final:
 step p k(nameRecHead table tail)s=Ok(signal,final)->step p k tail(exprViewState table s)=Ok(signal,final).
Proof.
 unfold nameRecHead;cbn[step evalC evalCmp evalE handleTagExpr handleTierExpr handleIndexExpr bind setLoc locals heap Nat.eqb].
 destruct(U(W 4294967295)<?U(locals s 0));cbn[bind];[discriminate|].
 unfold ldc,checked,mapResult.
 change(evalBin BAnd(evalBin BShr(locals s 0)(W 26))(W 31))with(handleTagSelector(locals s 0)).
 destruct(getZ table(U(handleTagSelector(locals s 0))))as[g|]eqn:Tag;cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
 destruct(negb(eqb(evalBin BAnd(evalBin BShr(locals s 0)(W 31))(W 1))(W 0)));cbn[bind heap locals setLoc Nat.eqb].
 - destruct(ld64(heap s)(tier0 1)(W 1))as[opened|error];cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
   destruct(eqb opened(W 0));cbn[bind heap locals setLoc Nat.eqb];[discriminate|].
   intro Run;unfold exprViewState,handleTagWord,getD;rewrite Tag;exact Run.
 - intro Run;unfold exprViewState,handleTagWord,getD;rewrite Tag;exact Run.
Qed.
End AguaLNameRecHead.
Print Assumptions AguaLNameRecHead.name_rec_head.
