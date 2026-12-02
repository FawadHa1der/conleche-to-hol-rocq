(** Every actual chain and emission store changes only workspace array200.
    In particular the allocation frontier and all source arenas survive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLHoistChainLoop AguaLHoistEmitOwn AguaLHoistEmitLoop.
Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLHoistChainLoop AguaLHoistEmitOwn AguaLHoistEmitLoop.
Unset Implicit Arguments.
Module AguaLHoistEmissionArrays.
Local Opaque U W add readWord set64 eqb.
Theorem chain order next out cursor link before finalCursor after array:
 ChainRun order next out cursor link before finalCursor after->array<>tier0 200->words after array=words before array.
Proof.
 intros Run Other;induction Run;[reflexivity|rewrite IHRun].
 unfold chainMemory;apply words_set64_other;exact Other.
Qed.
Theorem own m order target out cursor index array:array<>tier0 200->
 words(ownMemory m order target out cursor index)array=words m array.
Proof.
 intro Other;unfold ownMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));
 [apply words_set64_other;exact Other|reflexivity].
Qed.
Theorem emit order total target heads next out cursor index before after array:
 EmitRun order total target heads next out cursor index before after->array<>tier0 200->words after array=words before array.
Proof.
 intros Run Other;induction Run as[cursor index m Done|cursor index before chainCursor middle after Active Chain Rest IH];[reflexivity|].
 rewrite IH,own by exact Other;exact(chain order next out cursor _ before chainCursor middle array Chain Other).
Qed.
End AguaLHoistEmissionArrays.
Print Assumptions AguaLHoistEmissionArrays.emit.
