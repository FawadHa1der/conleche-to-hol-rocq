(** Original vi_nparams selects the source head parameter count and invokes
    the actual full agreement loop; the returned parser bound is derived. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeLimits
 AguaLFrontInductiveTypeCheckCode AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveRecTraversalSource
 AguaLFrontInductiveNestedSource AguaLInductiveParameters.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeLimits
 AguaLFrontInductiveTypeCheckCode AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveRecTraversalSource
 AguaLFrontInductiveNestedSource AguaLInductiveParameters.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveNparams.
Local Opaque U W add eqb ld64 exec invoke.
Theorem inductive_nparams p fuel:
 lookup p "vi_nparams"=Some exactViNparams->lookup p "vi_np_go"=Some exactViNpGo->
 forall s base records returned final,TypeVector(heap s)base records->Forall TypeLimits records->Z.of_nat(List.length records)<wordModulus->
 invoke p(exec p fuel)"vi_nparams"[base;W(Z.of_nat(List.length records))]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(firstTypeParams records))]/\
 Forall(fun record=>typeNumParams record=firstTypeParams records)records/\Z.of_nat(firstTypeParams records)<1000000000000000000.
Proof.
 intros Lookup Loop s base records returned final Records Limits CountBound Run.
 pose proof(first_parameters_limit records Limits)as Bound.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViNparams)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)viNparamsBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length records))]))=Ok(signal,last))in Body.
 set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length records))]))in *.
 unfold viNparamsBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
 rewrite(bounded_natural_zero(List.length records)CountBound)in Body.
 destruct records as[|record records];cbn[List.length Nat.eqb bind]in Body.
 - injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
   split;[destruct s;reflexivity|split;[exact Returned|split;[constructor|exact Bound]]].
 - destruct(Records 0%nat record eq_refl)as[Owned Stored];rewrite first_type_address in Stored.
   pose proof(Stored 9%nat ltac:(lia))as[Cell Fit];cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Cell,Fit.
   change(readWord(heap s)(tier0 70)(add base(W 10))=W(Z.of_nat(typeNumParams record)))in Cell.
   cbn[initial heap locals localsInit nth]in Body.
   destruct(ld64(heap s)(tier0 70)(add base(W 10)))as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ Read)as Value;rewrite Cell in Value;subst value.
   cbn[setLoc heap locals Nat.eqb]in Body.
   match type of Body with context[invoke ?program ?continuation "vi_np_go" ?args ?state]=>
    destruct(invoke program continuation "vi_np_go" args state)as[[values after]|error]eqn:Call
   end;cbn[bind]in Body;[|discriminate].
   destruct(inductive_parameters p fuel Loop(setLoc initial 2(W(Z.of_nat(typeNumParams record))))base(record::records)(typeNumParams record)0
    values after Records CountBound ltac:(unfold wordModulus;lia)Fit Call)as[After[Values Checked]].
   subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
   split;[destruct s;reflexivity|split;[exact Returned|split;[apply checked_records_all;exact Checked|exact Bound]]].
Qed.
End AguaLInductiveNparams.
Print Assumptions AguaLInductiveNparams.inductive_nparams.
