(** Actual invocation wrappers for the let and projection arms. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaPackKey AguaLArenaLevelColumnCode
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode AguaLHoistLetTrace AguaLHoistProjTrace.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaPackKey AguaLArenaLevelColumnCode
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOtherInvoke.
Local Opaque U W.
Theorem let_execution p fuel name walkName s key index current target stack count limit values final:
 lookup p name=Some(exactHoistOther(letTail walkName))->
 (forall args start returned last,invoke p(exec p(Nat.pred fuel))walkName args start=Ok(returned,last)->HoistFrame(heap start)(heap last))->
 invoke p(exec p fuel)name[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists values1 after1 values2 after2 values3 after3,
 invoke p(exec p(Nat.pred fuel))walkName
  [keyLow(doubleWord(heap s)20(handleTierWord key)(handleIndexWord key));index;current;target;stack;count;limit]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(values1,after1)/\
 invoke p(exec p(Nat.pred fuel))walkName
  [keyHigh(doubleWord(heap s)20(handleTierWord key)(handleIndexWord key));index;current;target;stack;walkCount values1;limit]
  (setLoc after1 5(walkCount values1))=Ok(values2,after2)/\
 invoke p(exec p(Nat.pred fuel))walkName
  [nextWord(heap s)20(handleTierWord key)(handleIndexWord key);index;current;target;stack;walkCount values2;limit]
  (setLoc after2 5(walkCount values2))=Ok(values3,after3)/\
 values=[walkCount values3]/\final=State(heap after3)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros Lookup Frame Run;apply invoke_body with(fd:=exactHoistOther(letTail walkName))in Run;[|exact Lookup].
 destruct Run as[signal[finished[Run[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(narrowHead(letTail walkName))(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))=Ok(signal,finished))in Run.
 apply AguaLHoistOtherCode.head in Run.
 destruct(AguaLHoistLetTrace.tail p(exec p fuel)walkName _ signal finished Frame Run)
 as[values1[after1[values2[after2[values3[after3[First[Second[Third[Signal[Finished Preserved]]]]]]]]]]].
 subst signal finished;exists values1,after1,values2,after2,values3,after3.
 split;[exact First|split;[exact Second|split;[exact Third|]]].
 split;[exact Values|split;[exact Final|rewrite Final;exact Preserved]].
Qed.
Theorem proj_execution p fuel name noteName walkName s key index current target stack count limit values final:
 lookup p name=Some(exactHoistOther(projTail noteName walkName))->
 (forall called args start returned last,(called=noteName\/called=walkName)->
  invoke p(exec p(Nat.pred fuel))called args start=Ok(returned,last)->HoistFrame(heap start)(heap last))->
 invoke p(exec p fuel)name[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists firstValues middle secondValues last,
 invoke p(exec p(Nat.pred fuel))noteName
  [keyLow(doubleWord(heap s)31(handleTierWord key)(handleIndexWord key));index;current;target;stack;count]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(firstValues,middle)/\
 invoke p(exec p(Nat.pred fuel))walkName
  [keyHigh(doubleWord(heap s)31(handleTierWord key)(handleIndexWord key));index;current;target;stack;walkCount firstValues;limit]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 values=[walkCount secondValues]/\final=State(heap last)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros Lookup Frame Run;apply invoke_body with(fd:=exactHoistOther(projTail noteName walkName))in Run;[|exact Lookup].
 destruct Run as[signal[finished[Run[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(narrowHead(projTail noteName walkName))(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))=Ok(signal,finished))in Run.
 apply AguaLHoistOtherCode.head in Run.
 destruct(AguaLHoistProjTrace.tail p(exec p fuel)noteName walkName _ signal finished Frame Run)
 as[firstValues[middle[secondValues[last[First[Second[Signal[Finished Preserved]]]]]]]].
 subst signal finished;exists firstValues,middle,secondValues,last;split;[exact First|split;[exact Second|]].
 split;[exact Values|split;[exact Final|rewrite Final;exact Preserved]].
Qed.
End AguaLHoistOtherInvoke.
Print Assumptions AguaLHoistOtherInvoke.let_execution.
Print Assumptions AguaLHoistOtherInvoke.proj_execution.
