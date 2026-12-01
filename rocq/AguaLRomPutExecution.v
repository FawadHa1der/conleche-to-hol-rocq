(** The actual ROM writer extracts its copy room from successful primitive
    bounds checks and exposes the exact copied memory and old pool handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLFrontPoolRoom
 AguaLFrontIdGet AguaLRomPoolMemory AguaLRomPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLFrontPoolRoom
 AguaLFrontIdGet AguaLRomPoolMemory AguaLRomPutCode.
Unset Implicit Arguments.
Module AguaLRomPutExecution.
Local Opaque U W add sub scanN ld64 set64 copy8w.
Theorem rom_put_invoke p name classes fuel s start count values final:
 lookup p name=Some(exactRomPut classes)->
 invoke p(exec p fuel)name[start;count]s=Ok(values,final)->
 values=[poolTop(heap s)]/\locals final=locals s/\
 heap final=romPoolMemory(heap s)(bytes(heap s)244)start count/\PoolRoom(heap s)(poolTop(heap s))count.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactRomPut classes)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 change(step p(exec p k)(romPutBody classes)(State(heap s)(localsInit[start;count]))=Ok(signal,last))in Body.
 cbn[romPutBody romPutAllocate romPutRoom romPutCopy step evalC evalE evalWarr evalArgs bind
 localsInit nth locals setLoc heap setHeap src8 evalCmp Nat.eqb]in Body.
 repeat match type of Body with
 |context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind setHeap heap]in Body;try discriminate
 |context[ld64 ?memory ?array ?index]=>destruct(ld64 memory array index)as[top|error]eqn:Read;cbn[bind setHeap heap]in Body;try discriminate
 end.
 pose proof(front_id_ld64 _ _ _ _ Read)as Top.
 change(poolTop(heap s)=top)in Top;subst top.
 change(evalBin BAdd(poolTop(heap s))count)with(add(poolTop(heap s))count)in Body.
 injection Body as Signal Last;subst signal last;cbn[retVal]in Values;subst final;cbn[heap setHeap setLoc]in *.
 split;[exact Values|split;[reflexivity|split;[reflexivity|]]].
 match goal with H:andb(blockBound _ _ _) _=true|-_=>
 apply andb_true_iff in H as[Room _];unfold blockBound in Room;apply Z.leb_le in Room;exact Room end.
Qed.
End AguaLRomPutExecution.
Print Assumptions AguaLRomPutExecution.rom_put_invoke.
