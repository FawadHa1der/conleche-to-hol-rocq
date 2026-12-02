(** Successful entry to the original dispatcher exposes its actual memo
    clear and the following physical tag read, before any dependency walk. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsStart.
Local Opaque U W add readWord dispatchBody.
Definition entryState current index row target stack count s:=State(heap s)(localsInit[current;index;row;target;stack;count]).
Definition taggedState returned after:=setLoc(setLoc after 6(walkCount returned))7(readWord(heap after)(tier0 67)(locals after 2)).
Theorem execution p fuel name clearName walkName blockName current index row target stack count s values final:
 lookup p name=Some(exactDeps clearName walkName blockName)->
 invoke p(exec p fuel)name[current;index;row;target;stack;count]s=Ok(values,final)->
 exists remaining returned after signal last,
 fuel=Datatypes.S remaining/\
 invoke p(exec p remaining)clearName[](entryState current index row target stack count s)=Ok(returned,after)/\
 step p(exec p remaining)(dispatchBody walkName blockName)(taggedState returned after)=Ok(signal,last)/\
 values=retVal signal/\heap final=heap last/\locals final=locals s.
Proof.
 intros Lookup Run;destruct fuel as[|remaining].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactDeps body exec depsBody step evalArgs bind]in Run.
   match type of Run with
   |context[invoke p ?interpreter clearName[]?start]=>
     change interpreter with(exec p remaining)in Run;
     destruct(invoke p(exec p remaining)clearName[]start)as[[returned after]|error]eqn:Clear;cbn[bind]in Run;[|discriminate]
   end.
   cbn[step evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
   destruct(ld64(heap after)(tier0 67)(locals after 2))as[tag|error]eqn:Tag;cbn[bind]in Run;[|discriminate].
   match type of Run with
   |context[step p ?interpreter(dispatchBody walkName blockName)?start]=>
     change interpreter with(exec p remaining)in Run;
     destruct(step p(exec p remaining)(dispatchBody walkName blockName)start)as[[signal last]|error]eqn:Branch;cbn[bind]in Run;[|discriminate]
   end.
   injection Run as Values Final;subst values final.
   exists remaining,returned,after,signal,last;split;[reflexivity|split;[exact Clear|split]].
   + unfold taggedState;rewrite(front_id_ld64 _ _ _ _ Tag);exact Branch.
   + repeat split;reflexivity.
Qed.
End AguaLHoistDepsStart.
Print Assumptions AguaLHoistDepsStart.execution.
