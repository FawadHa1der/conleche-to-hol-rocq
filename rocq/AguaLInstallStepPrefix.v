(** The literal installer counts the table, flushes caches and opens scratch
    storage before entering its declaration dispatcher. These are actual
    invocations from the successful enclosing run, not assumed outcomes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepPrefix.
Definition stepBody countName flushName scratchName actionName noneName someName:=
 Seq(Call[2%nat]countName[])
 (Seq(Call[6%nat]flushName[])
 (Seq(Call[6%nat]scratchName[])
 (Seq(Call[3%nat;4%nat;5%nat]actionName[Var 0;Var 1])
 (Seq(Ite(Compare Eq(Var 4)(Const(W 0)))
   (Call[6%nat]noneName[Var 1;Var 3;Var 2])
   (Call[6%nat]someName[Var 0;Var 1;Var 3;Var 2;Var 5]))
 (Return[Var 3]))))).
Definition stepFunction countName flushName scratchName actionName noneName someName:=
 FunDecl 2 7(stepBody countName flushName scratchName actionName noneName someName).
Local Opaque U W add eqb.
Theorem execution p fuel stepName countName flushName scratchName actionName noneName someName
 index accumulator s values final:
 lookup p stepName=Some(stepFunction countName flushName scratchName actionName noneName someName)->
 invoke p(exec p fuel)stepName[index;accumulator]s=Ok(values,final)->
 exists k countedValues counted flushedValues flushed scratchValues opened actionValues actionFinal,
 fuel=Datatypes.S k/\
 invoke p(exec p k)countName[](State(heap s)(localsInit[index;accumulator]))=Ok(countedValues,counted)/\
 invoke p(exec p k)flushName[](setLocs counted[2%nat]countedValues)=Ok(flushedValues,flushed)/\
 invoke p(exec p k)scratchName[](setLocs flushed[6%nat]flushedValues)=Ok(scratchValues,opened)/\
 invoke p(exec p k)actionName[index;accumulator](setLocs opened[6%nat]scratchValues)=Ok(actionValues,actionFinal).
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[stepFunction body exec stepBody step evalArgs evalE bind locals localsInit nth heap]in Run.
   match type of Run with
   |context[invoke p ?interpreter countName[]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)countName[]start)as[[countedValues counted]|error]eqn:Count;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)countName _ start countedValues counted Count)as CountLocals
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind]in Run.
   match type of Run with
   |context[invoke p ?interpreter flushName[]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)flushName[]start)as[[flushedValues flushed]|error]eqn:Flush;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)flushName _ start flushedValues flushed Flush)as FlushLocals
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind]in Run.
   match type of Run with
   |context[invoke p ?interpreter scratchName[]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)scratchName[]start)as[[scratchValues opened]|error]eqn:Scratch;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)scratchName _ start scratchValues opened Scratch)as ScratchLocals
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind]in Run.
   rewrite ScratchLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite FlushLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite CountLocals in Run.
   cbn[setLocs setLoc locals hd tl Nat.eqb localsInit nth]in Run.
   match type of Run with
   |context[invoke p ?interpreter actionName[index;accumulator]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)actionName[index;accumulator]start)as[[actionValues actionFinal]|error]eqn:Action;
     cbn[bind]in Run;[|discriminate]
   end.
   exists fuel,countedValues,counted,flushedValues,flushed,scratchValues,opened,actionValues,actionFinal.
   repeat split;assumption||reflexivity.
Qed.
End AguaLInstallStepPrefix.
Print Assumptions AguaLInstallStepPrefix.execution.
