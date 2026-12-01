(** Successful original clear calls restore the caller and establish the
    empty logical map from the old, possibly occupied stamped array. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearEmpty.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearEmpty.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoClearInvoke.
Theorem memo_clear_invoke p name schema fuel s values final:
 lookup p name=Some(exactMemoClear schema)->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 values=[W 0]/\final=setHeap s(memoClearMemory schema(heap s))/\
 eqb(add(readWord(heap s)(tier0 1)(memoControl schema))(W 2))(W 0)=false/\
 bound(memoControl schema)(words(heap s)(tier0 1))=true/\
 bound(add(memoControl schema)(W 1))(words(heap s)(tier0 1))=true.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactMemoClear schema)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(memoClearBody schema)(State(heap s)(localsInit[]))=Ok(r,last))in Body.
 destruct(memo_clear_body p(exec p fuel)schema(State(heap s)(localsInit[]))r last Body)
 as[Signal[Last[Guard Bounds]]].
 subst r last final;cbn[retVal]in Values;split;[exact Values|split;[reflexivity|exact(conj Guard Bounds)]].
Qed.
Theorem memo_clear_invoke_empty K V schema codec VR p name fuel s values final table:
 memoArray schema<>1%nat->
 lookup p name=Some(exactMemoClear schema)->
 MemoRelation K V schema codec VR(heap s)table->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 heap final=memoClearMemory schema(heap s)/\
 MemoRelation K V schema codec VR(heap final)(fun _=>None).
Proof.
 intros Other Lookup Relation Run.
 destruct(memo_clear_invoke p name schema fuel s values final Lookup Run)as[Values[Output[Guard[Bound Next]]]].
 subst final;split;[exact Values|split;[reflexivity|split;[reflexivity|]]].
 apply memo_clear_empty with(table:=table);[exact Other|exact Relation|exact Bound|apply eqb_false;exact Guard].
Qed.
End AguaLArenaMemoClearInvoke.
Print Assumptions AguaLArenaMemoClearInvoke.memo_clear_invoke_empty.
