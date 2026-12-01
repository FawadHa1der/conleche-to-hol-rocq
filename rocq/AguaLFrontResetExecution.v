(** Complete source reset execution, with dense store bounds and sparse
    overflow checks extracted from the executed program itself. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLFrontResetCode AguaLFrontResetCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLFrontResetCode AguaLFrontResetCalls.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetExecution.
Local Opaque W U set64.
Theorem front_reset_body p fuel names levels exprs s signal final:
 lookup p names=Some(exactMemoClear(MemoSchema 72(W 64)))->
 lookup p levels=Some(exactMemoClear(MemoSchema 73(W 66)))->
 lookup p exprs=Some(exactMemoClear(MemoSchema 74(W 68)))->
 step p(exec p fuel)(frontResetBody names levels exprs)s=Ok(signal,final)->
 signal=Returned[W 0]/\heap final=frontResetMemory(heap s)/\
 bound(W 70)(words(heap s)(tier0 1))=true/\
 bound(W 71)(words(heap s)(tier0 1))=true/\
 bound(W 72)(words(heap s)(tier0 1))=true/\ResetSparseAccepted(frontResetPrefix(heap s)).
Proof.
 intros Names Levels Exprs Run;cbn[frontResetBody step evalE bind]in Run.
 destruct(bound(W 70)(words(heap s)(tier0 1)))eqn:B70;cbn[bind]in Run;[|discriminate].
 cbn[heap setHeap]in Run.
 destruct(bound(W 71)(words(set64(heap s)(tier0 1)(W 70)(W 0))(tier0 1)))eqn:B71;cbn[bind]in Run;[|discriminate].
 cbn[heap setHeap]in Run.
 destruct(bound(W 72)(words(set64(set64(heap s)(tier0 1)(W 70)(W 0))(tier0 1)(W 71)(W 0))(tier0 1)))eqn:B72;cbn[bind]in Run;[|discriminate].
 change(step p(exec p fuel)(frontResetCalls names levels exprs)
 (setHeap s(frontResetPrefix(heap s)))=Ok(signal,final))in Run.
 destruct(front_reset_calls p fuel names levels exprs(setHeap s(frontResetPrefix(heap s)))signal final Names Levels Exprs Run)
 as[Signal[Memory Accepted]].
 split;[exact Signal|split;[exact Memory|split;[reflexivity|split]]].
 - unfold bound in B71|-*;rewrite size_set64 in B71;exact B71.
 - split;[unfold bound in B72|-*;rewrite !size_set64 in B72;exact B72|exact Accepted].
Qed.
Theorem front_reset_invoke p name names levels exprs fuel s values final:
 lookup p name=Some(exactFrontReset names levels exprs)->
 lookup p names=Some(exactMemoClear(MemoSchema 72(W 64)))->
 lookup p levels=Some(exactMemoClear(MemoSchema 73(W 66)))->
 lookup p exprs=Some(exactMemoClear(MemoSchema 74(W 68)))->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\heap final=frontResetMemory(heap s)/\
 bound(W 70)(words(heap s)(tier0 1))=true/\
 bound(W 71)(words(heap s)(tier0 1))=true/\
 bound(W 72)(words(heap s)(tier0 1))=true/\ResetSparseAccepted(frontResetPrefix(heap s)).
Proof.
 intros Lookup Names Levels Exprs Run;apply invoke_body with(fd:=exactFrontReset names levels exprs)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(frontResetBody names levels exprs)(State(heap s)(localsInit[]))=Ok(r,last))in Body.
 destruct(front_reset_body p fuel names levels exprs(State(heap s)(localsInit[]))r last Names Levels Exprs Body)
 as[Signal[Memory Rest]].
 subst r final;cbn[retVal]in Values;split;[exact Values|split;[reflexivity|exact(conj Memory Rest)]].
Qed.
End AguaLFrontResetExecution.
Print Assumptions AguaLFrontResetExecution.front_reset_invoke.
