(** The actual right-imax helper rejects the zero-node branch without
    allocating or invoking any recursive comparison. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandleTagTable AguaLArenaLevelStores
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelIMaxCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandleTagTable AguaLArenaLevelStores
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelIMaxCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxRightZero.
Local Opaque invoke exec.
Theorem level_imax_right_zero_body p fuel levels s signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->
 step p(exec p fuel)levelIMaxRightBody s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[W 0].
Proof.
 intros NodeLookup Stores Zero Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 2)Syntax.LZero values after NodeLookup Stores Zero Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 apply runtime_skip_branch in Tail;[|reflexivity].
 cbn[step evalArgs evalE bind]in Tail;injection Tail as Signal Final.
 subst signal final;split;reflexivity.
Qed.
Theorem level_imax_right_zero p fuel levels s budget input zero offset returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_imax_r"=Some exactLevelIMaxRight->
 LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke p(exec p fuel)"lv_imax_r"[budget;input;zero;offset]s=Ok(returned,final)->final=s/\returned=[W 0].
Proof.
 intros NodeLookup Lookup Stores Zero Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelIMaxRight)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelIMaxRight)with levelIMaxRightBody in Body.
 destruct(level_imax_right_zero_body p fuel levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))signal last NodeLookup Stores Zero Body)
 as[Heap Signal].
 subst signal final;cbn[heap retVal]in Heap,Returned|-*;rewrite Heap;split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLLevelIMaxRightZero.
Print Assumptions AguaLLevelIMaxRightZero.level_imax_right_zero.
