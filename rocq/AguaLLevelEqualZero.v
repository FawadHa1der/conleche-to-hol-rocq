(** Complete original lv_eq against a finite zero level. No comparator
    result is supplied: both the fast same-handle branch and the actual
    node/child-call path return exactly the source zero decision. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaLevelStores AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeSelectedReturn
 AguaLLevelEqualCode AguaLLevelEqualSame AguaLLevelZeroMeaning AguaLLevelEqualZeroNodes.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaLevelStores AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeSelectedReturn
 AguaLLevelEqualCode AguaLLevelEqualSame AguaLLevelZeroMeaning AguaLLevelEqualZeroNodes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEqualZero.
Local Opaque invoke exec.
Theorem level_equal_zero p fuel levels s left right value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_eq"=Some exactLevelEqual->LevelStores levels(heap s)->
 RuntimeLevelRead levels(heap s)left value->RuntimeLevelRead levels(heap s)right Syntax.LZero->
 invoke p(exec p fuel)"lv_eq"[left;right]s=Ok(returned,final)->final=s/\returned=[zeroReply value].
Proof.
 intros NodeLookup Lookup Stores Left Right Run;destruct(eqb left right)eqn:Same.
 - apply eqb_spec in Same;subst right.
   pose proof(runtime_same_zero _ _ _ _ Left Right)as Value;subst value.
   exact(level_equal_same p fuel s left returned final Lookup Run).
 - destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
   apply invoke_body with(fd:=exactLevelEqual)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactLevelEqual)with levelEqualBody in Body.
   apply runtime_skip_branch in Body.
   + destruct(level_equal_zero_nodes p fuel levels(State(heap s)(localsInit[left;right]))value signal last NodeLookup Lookup Stores Left Right Body)as[Memory Signal].
     subst signal final;cbn[heap retVal]in Memory,Returned|-*;rewrite Memory;split;[destruct s;reflexivity|exact Returned].
   + cbn[evalC evalCmp evalE bind locals localsInit nth];rewrite Same;reflexivity.
Qed.
End AguaLLevelEqualZero.
Print Assumptions AguaLLevelEqualZero.level_equal_zero.
