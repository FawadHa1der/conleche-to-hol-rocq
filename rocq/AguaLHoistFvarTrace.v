(** The actual free-variable arm calls the walk on its stored type. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFrontIdGet AguaLArenaLevelColumnCode AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFrontIdGet AguaLArenaLevelColumnCode AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistFvarTrace.
Local Opaque U W ld64 add mul.
Theorem tail p k walkName s signal final:
 step p k(fvarTail walkName)s=Ok(signal,final)->
 exists returned last,
 invoke p k walkName(walkArgs(nextWord(heap s)25(locals s 7)(locals s 8))s)s=Ok(returned,last)/\
 signal=Returned[walkCount returned]/\final=setLoc last 5(walkCount returned).
Proof.
 intro Run;unfold fvarTail,walkCall,nextIndex,doubleIndex in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tierA 25(locals s 7))(add(mul(locals s 8)(W 2))(W 1)))as[ty|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k walkName[ty;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;locals s 6]s)
 as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run;injection Run as Signal Output;subst signal final.
 exists returned,last;unfold walkArgs,nextWord;rewrite(front_id_ld64 _ _ _ _ Read);exact(conj Call(conj eq_refl eq_refl)).
Qed.
Theorem execution p fuel name walkName s key index current target stack count limit values final:
 lookup p name=Some(exactHoistOther(fvarTail walkName))->
 invoke p(exec p fuel)name[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists returned last,
 invoke p(exec p(Nat.pred fuel))walkName
  [nextWord(heap s)25(handleTierWord key)(handleIndexWord key);index;current;target;stack;count;limit]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(returned,last)/\
 values=[walkCount returned]/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactHoistOther(fvarTail walkName))in Run;[|exact Lookup].
 destruct Run as[signal[finished[Run[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(narrowHead(fvarTail walkName))(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))=Ok(signal,finished))in Run.
 apply AguaLHoistOtherCode.head in Run.
 destruct(tail p(exec p fuel)walkName _ signal finished Run)as[returned[last[Call[Signal Finished]]]].
 subst signal finished;exists returned,last;exact(conj Call(conj Values Final)).
Qed.
End AguaLHoistFvarTrace.
Print Assumptions AguaLHoistFvarTrace.execution.
