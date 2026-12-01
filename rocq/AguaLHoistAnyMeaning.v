(** Zero from the real target scan is equivalent to every scanned cell
    being zero; the statement covers the complete finite traversal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLPrepareOutputJoin.
Import X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLPrepareOutputJoin.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistAnyMeaning.
Local Opaque U W add readWord.
Theorem zero_test value:(U value=?0)=true<->value=W 0.
Proof. rewrite Z.eqb_eq;split;[intro Same;apply U_injective;rewrite Same,U_W;reflexivity|intro Same;rewrite Same,U_W;reflexivity]. Qed.
Theorem all_zero n:forall m base index,
 hoistAny n m base index=false<->forall offset,(offset<n)%nat->readWord m(tier0 200)(add base(advance index offset))=W 0.
Proof.
 induction n as[|n IH];intros m base index.
 - split;[intros _ offset Inside;lia|intro All;reflexivity].
 - cbn[hoistAny];destruct(U(readWord m(tier0 200)(add base index))=?0)eqn:Here.
   + apply zero_test in Here;rewrite IH;split.
     * intros Tail[|offset]Inside;[exact Here|apply Tail;lia].
     * intros All offset Inside;exact(All(Datatypes.S offset)ltac:(lia)).
   + split;[discriminate|intro All;pose proof(All 0%nat ltac:(lia))as Head;cbn[advance]in Head;apply zero_test in Head;congruence].
Qed.
End AguaLHoistAnyMeaning.
Print Assumptions AguaLHoistAnyMeaning.all_zero.
