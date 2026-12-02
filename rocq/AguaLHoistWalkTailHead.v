(** Actual tag-table lookup and tier check deliver the precise dispatch
    state without changing any source memory or the original arguments. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode AguaLHoistWalkTailCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode AguaLHoistWalkTailCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkTailHead.
Local Opaque U W evalBin ld64 eqb.
Theorem head p k table s signal final:
 step p k(walkTail table)s=Ok(signal,final)->step p k walkCases(walkState table s)=Ok(signal,final).
Proof.
 unfold walkTail,walkTierCheck;cbn[step evalC evalCmp evalE handleTagExpr handleTierExpr handleIndexExpr bind setLoc locals heap Nat.eqb].
 unfold ldc,checked,mapResult.
 change(evalBin BAnd(evalBin BShr(locals s 0)(W 26))(W 31))with(handleTagSelector(locals s 0)).
 destruct(getZ table(U(handleTagSelector(locals s 0))))as[g|]eqn:Tag;cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
 destruct(negb(eqb(evalBin BAnd(evalBin BShr(locals s 0)(W 31))(W 1))(W 0)));cbn[bind heap locals setLoc Nat.eqb].
 - destruct(ld64(heap s)(tier0 1)(W 1))as[opened|error];cbn[bind heap locals setLoc Nat.eqb];[|discriminate].
   destruct(eqb opened(W 0));cbn[bind heap locals setLoc Nat.eqb];[discriminate|].
   intro Run;unfold walkState,handleTagWord,getD;rewrite Tag;exact Run.
 - intro Run;unfold walkState,handleTagWord,getD;rewrite Tag;exact Run.
Qed.
Theorem arguments table s i:(i<7)%nat->locals(walkState table s)i=locals s i.
Proof.
 intro Low;unfold walkState;cbn[setLoc locals].
 assert(A:(i=?13)%nat=false)by(apply Nat.eqb_neq;lia).
 assert(B:(i=?12)%nat=false)by(apply Nat.eqb_neq;lia).
 assert(C:(i=?11)%nat=false)by(apply Nat.eqb_neq;lia).
 rewrite A,B,C;reflexivity.
Qed.
End AguaLHoistWalkTailHead.
Print Assumptions AguaLHoistWalkTailHead.head.
