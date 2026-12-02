(** The original pair-arm call exposes its two actual recursive calls,
    their exact child handles, and count threaded between them. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLHoistWideHandle AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLHoistWideHandle AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistPairInvoke.
Local Opaque U W ld64 half32b.
Theorem body p k wide array walkName s signal final:
 (array<75)%nat->array<>1%nat->
 (forall args start values last,invoke p k walkName args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p k(pairBody wide array walkName)s=Ok(signal,final)->
 exists firstValues middle secondValues last,
 invoke p k walkName
  [pairLow(heap s)wide array(locals s 0);locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;locals s 6]
  (pairState wide s)=Ok(firstValues,middle)/\
 invoke p k walkName
  [pairHigh(heap s)wide array(locals s 0);locals s 1;locals s 2;locals s 3;locals s 4;walkCount firstValues;locals s 6]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 signal=Returned[walkCount secondValues]/\final=setLoc last 5(walkCount secondValues)/\
 HoistFrame(heap s)(heap final).
Proof.
 intros Array Other Frame Run;pose proof(AguaLHoistPairCode.head p k wide array walkName s signal final Run)as Tail.
 exact(AguaLHoistPairTrace.tail p k array walkName(pairState wide s)signal final Array Other Frame Tail).
Qed.
Theorem execution p fuel name wide array walkName s key index current target stack count limit values final:
 lookup p name=Some(exactHoistPair wide array walkName)->(array<75)%nat->array<>1%nat->
 (forall args start returned last,invoke p(exec p(Nat.pred fuel))walkName args start=Ok(returned,last)->HoistFrame(heap start)(heap last))->
 invoke p(exec p fuel)name[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists firstValues middle secondValues last,
 invoke p(exec p(Nat.pred fuel))walkName
  [pairLow(heap s)wide array key;index;current;target;stack;count;limit]
  (pairState wide(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(firstValues,middle)/\
 invoke p(exec p(Nat.pred fuel))walkName
  [pairHigh(heap s)wide array key;index;current;target;stack;walkCount firstValues;limit]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 values=[walkCount secondValues]/\final=State(heap last)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros Lookup Array Other Frame Run;apply invoke_body with(fd:=exactHoistPair wide array walkName)in Run;[|exact Lookup].
 destruct Run as[signal[finished[Run[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(pairBody wide array walkName)(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))=Ok(signal,finished))in Run.
 destruct(body p(exec p fuel)wide array walkName(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))signal finished Array Other Frame Run)
 as[firstValues[middle[secondValues[last[First[Second[Signal[Finished Preserved]]]]]]]].
 subst signal finished;cbn[retVal]in Values;exists firstValues,middle,secondValues,last;split;[exact First|split;[exact Second|]].
 split;[exact Values|split;[exact Final|rewrite Final;exact Preserved]].
Qed.
End AguaLHoistPairInvoke.
Print Assumptions AguaLHoistPairInvoke.execution.
