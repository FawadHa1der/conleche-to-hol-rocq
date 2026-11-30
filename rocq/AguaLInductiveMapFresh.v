(** The original vi_map always returns the actual freshly allocated base.
    This strengthens ownership composition without changing the frozen map
    proofs and uses only the interpreter's real caller-local restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveMapCode.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveMapCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveMapFresh.
Local Opaque U W exec invoke.
Theorem map_output_fresh p fuel s base count stride offset kind returned final:
 lookup p "vi_map"=Some exactViMap->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->WorkReady(heap s)71->
 invoke p(exec p fuel)"vi_map"[base;count;stride;offset;kind]s=Ok(returned,final)->
 exists output,returned=[output;count]/\U output=U(readWord(heap s)(tier0 71)(W 0))+1.
Proof.
 intros Lookup AllocateLookup Ready Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViMap)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)viMapBody(State(heap s)(localsInit[base;count;stride;offset;kind]))=Ok(signal,last))in Body.
 set(initial:=State(heap s)(localsInit[base;count;stride;offset;kind]))in *.
 unfold viMapBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
 destruct(invoke p(exec p fuel)"ifl_alloc"[W 0]initial)as[[allocatedValues allocated]|error]eqn:Allocate;cbn[bind]in Body;[|discriminate].
 destruct(work_alloc_ready_execution p fuel "ifl_alloc" 71 initial(W 0)allocatedValues allocated AllocateLookup Ready Allocate)
 as[AllocateLocals[output[AllocateValues[Base[Header[AfterReady[Frame Prefix]]]]]]];subst allocatedValues.
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 match type of Body with context[invoke ?program ?continuation "vi_map_go" ?args ?state]=>
  destruct(invoke program continuation "vi_map_go" args state)as[[values after]|error]eqn:Call end;cbn[bind]in Body;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as AfterLocals.
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AfterLocals in Body;cbn[setLoc heap locals Nat.eqb]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 injection Body as Signal Last;subst signal last;cbn[retVal]in Returned.
 exists output;split;[exact Returned|exact Base].
Qed.
End AguaLInductiveMapFresh.
Print Assumptions AguaLInductiveMapFresh.map_output_fresh.
