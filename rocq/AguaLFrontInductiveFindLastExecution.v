(** The accepted original recursive lookup yields the exact physical reverse
    search relation, returns exactly two words and preserves all caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFrontIdGet AguaLFirstCallAccepted AguaLFrontInductiveFindLastCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFrontIdGet AguaLFirstCallAccepted AguaLFrontInductiveFindLastCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFindLastExecution.
Local Opaque U W add sub eqb exec invoke ld64.
Theorem ind_find_last p fuel:lookup p "ifl_find_last"=Some exactIndFindLast->
 forall s base target count returned final,
 invoke p(exec p fuel)"ifl_find_last"[base;target;count]s=Ok(returned,final)->
 final=s /\ exists flag index,returned=[flag;index]/\FindLast(heap s)base target count flag index.
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros s base target count returned final Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactIndFindLast)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)indFindLastBody(State(heap s)(localsInit[base;target;count]))=Ok(signal,last))in Body.
   unfold indFindLastBody in Body;cbn[step evalC evalE evalCmp evalBin evalArgs bind heap locals localsInit nth]in Body.
   destruct(eqb count(W 0))eqn:Zero;cbn[bind heap locals localsInit nth]in Body.
   + injection Body as <- <-;subst final;cbn[retVal]in Returned;split;[destruct s;reflexivity|].
     exists(W 0),(W 0);split;[exact Returned|constructor;exact Zero].
   + destruct(ld64(heap s)(tier0 71)(sub(add base count)(W 1)))as[value|error]eqn:Read;cbn[bind heap locals localsInit nth]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value.
     destruct(eqb value target)eqn:Match;cbn[bind heap locals localsInit nth]in Body.
     * injection Body as <- <-;subst final;cbn[retVal]in Returned;split;[destruct s;reflexivity|].
       exists(W 1),(sub count(W 1));split;[exact Returned|apply found;[exact Zero|rewrite Value;exact Match]].
     * destruct(invoke p(exec p fuel)"ifl_find_last"[base;target;sub count(W 1)](State(heap s)(localsInit[base;target;count])))as[[values after]|error]eqn:Call;cbn[bind heap locals localsInit nth]in Body;[|discriminate].
       destruct(IH _ _ _ _ _ _ Call)as[After[flag[index[Values Search]]]].
       subst after values;cbn[setLocs setLoc locals Nat.eqb hd tl]in Body.
       injection Body as <- <-;subst final;cbn[retVal]in Returned;split;[destruct s;reflexivity|].
       exists flag,index;split;[exact Returned|eapply earlier;[exact Zero|rewrite Value;exact Match|exact Search]].
Qed.
End AguaLFrontInductiveFindLastExecution.
Print Assumptions AguaLFrontInductiveFindLastExecution.ind_find_last.
