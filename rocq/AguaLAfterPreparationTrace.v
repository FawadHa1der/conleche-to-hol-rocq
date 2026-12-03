(** Recover the actual post-preparation pin initialization, full installation
    fold and parallel-check invocation from successful source execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAfterPreparationTrace.
Definition afterBody pinName foldName compactName:=
 Seq(Call[2%nat]pinName[])
 (Seq(Assign 3(Ld64 67(Const(W 0))))
 (Seq(Call[4%nat]foldName[Const(W 0);Var 3;Const(W 0)])
 (Seq(Call[2%nat]compactName[Var 4;Var 0])
 (Return[Binary BAdd(Const(W 9223372036854775808))(Ld64 1(Const(W 130)))])))).
Local Opaque U W exec invoke ld64.
Theorem execution p fuel pinName foldName compactName s signal final:
 step p(exec p fuel)(afterBody pinName foldName compactName)s=Ok(signal,final)->
 exists pinValues pinned count foldValues installed compactValues compacted,
 invoke p(exec p fuel)pinName[]s=Ok(pinValues,pinned)/\
 ld64(heap pinned)(tier0 67)(W 0)=Ok count/\
 invoke p(exec p fuel)foldName[W 0;count;W 0](setLoc(setLocs pinned[2%nat]pinValues)3 count)=Ok(foldValues,installed)/\
 invoke p(exec p fuel)compactName[hd(W 0)foldValues;locals s 0%nat](setLocs installed[4%nat]foldValues)=Ok(compactValues,compacted).
Proof.
 intro Run;cbn[afterBody step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)pinName[]s)as[[pinValues pinned]|error]eqn:Pins;
 cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p(exec p fuel)pinName[]s pinValues pinned Pins)as PinLocals.
 cbn[step evalE setLocs setLoc heap locals hd tl Nat.eqb bind]in Run.
 destruct(ld64(heap pinned)(tier0 67)(W 0))as[count|error]eqn:Count;
 cbn[bind step evalArgs evalE setLoc locals Nat.eqb]in Run;[|discriminate].
 match type of Run with
 |context[invoke p ?interpreter foldName[W 0;count;W 0]?start]=>
   change interpreter with(exec p fuel)in Run;
   destruct(invoke p(exec p fuel)foldName[W 0;count;W 0]start)as[[foldValues installed]|error]eqn:Fold;
   cbn[bind]in Run;[|discriminate];
   pose proof(@invoke_locals p(exec p fuel)foldName _ start foldValues installed Fold)as FoldLocals
 end.
 cbn[step evalArgs evalE setLocs setLoc locals hd tl Nat.eqb bind]in Run.
 rewrite FoldLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run;rewrite PinLocals in Run.
 match type of Run with
 |context[invoke p ?interpreter compactName[hd(W 0)foldValues;locals s 0%nat]?start]=>
   change interpreter with(exec p fuel)in Run;
   destruct(invoke p(exec p fuel)compactName[hd(W 0)foldValues;locals s 0%nat]start)
    as[[compactValues compacted]|error]eqn:Compact;cbn[bind]in Run;[|discriminate]
 end.
 exists pinValues,pinned,count,foldValues,installed,compactValues,compacted.
 repeat split;assumption.
Qed.
End AguaLAfterPreparationTrace.
Print Assumptions AguaLAfterPreparationTrace.execution.
