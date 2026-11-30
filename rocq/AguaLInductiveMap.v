(** Complete original vi_map allocates the real output segment and invokes
    the proved scan. Its physical result includes exact source order and
    lifetime of every previously allocated list word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkReady
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLInductiveMapGo.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkReady
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLInductiveMapGo.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveMap.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_map{A}p expressions(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):
 lookup p "vi_map"=Some exactViMap->lookup p "vi_map_go"=Some exactViMapGo->
 lookup p "ifl_push"=Some(exactWorkPush 71 "ifl_alloc")->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 MapGetterCorrect p expressions Inv decode Meaning->
 (forall m final,WordStoreFrame[71]%nat m final->Inv m->Inv final)->
 (forall m final,Inv m->Inv final->WordStoreFrame[71]%nat m final->forall handle value,Meaning m handle value->Meaning final handle value)->
 forall fuel s base stride offset ids returned final,
 Inv(heap s)->WorkReady(heap s)71->MapFields(heap s)base stride offset ids->Z.of_nat(List.length ids)<wordModulus->
 invoke p(exec p fuel)"vi_map"[base;W(Z.of_nat(List.length ids));stride;offset;viMapKind expressions]s=Ok(returned,final)->
 locals final=locals s/\Inv(heap final)/\WorkReady(heap final)71/\
 exists output values handles,returned=[output;W(Z.of_nat(List.length ids))]/\
 Forall2(fun id value=>decode id=Some value)ids values/\Forall2(Meaning(heap final))handles values/\
 WorkSegment(heap final)71 output handles/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup GoLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel s base stride offset ids returned final Invariant Ready Fields CountBound Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViMap)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)viMapBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length ids));stride;offset;viMapKind expressions]))=Ok(signal,last))in Body.
 set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length ids));stride;offset;viMapKind expressions]))in *.
 unfold viMapBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
 destruct(invoke p(exec p fuel)"ifl_alloc"[W 0]initial)as[[allocatedValues allocated]|error]eqn:Allocate;cbn[bind]in Body;[|discriminate].
 destruct(work_alloc_ready_execution p fuel "ifl_alloc" 71 initial(W 0)allocatedValues allocated AllocLookup Ready Allocate)
  as[AllocateLocals[output[AllocateValues[Base[Header[Ready'[Frame Prefix]]]]]]];subst allocatedValues.
 change(U(W 0))with 0 in Header;rewrite Z.add_0_r in Header.
 cbn[initial heap]in Base,Header,Frame,Prefix.
 assert(Invariant':Inv(heap allocated))by(eapply InvFrame;[exact Frame|exact Invariant]).
 assert(Fields':MapFields(heap allocated)base stride offset ids)by(eapply map_fields_frame;[exact Frame|exact Fields]).
 assert(Segment:WorkSegment(heap allocated)71 output[]).
 { apply work_segment_empty;rewrite Header;exact Base. }
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 match type of Body with context[invoke ?program ?continuation "vi_map_go" ?args ?state]=>
  destruct(invoke program continuation "vi_map_go" args state)as[[values after]|error]eqn:Call end;cbn[bind]in Body;[|discriminate].
 match type of Call with invoke _ _ _ _ ?state=_=>
  destruct(inductive_map_go p expressions Inv decode Meaning GoLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel state base stride offset ids 0 output[]values after Invariant' Ready' Segment Fields' CountBound ltac:(unfold wordModulus;lia)Call)
  as[Values[AfterLocals[AfterInvariant[AfterReady[decoded[handles[Decoded[Meanings[AfterSegment[AfterFrame AfterPrefix]]]]]]]]]]
 end;subst values.
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AfterLocals in Body;cbn[setLoc heap locals Nat.eqb]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
 split;[reflexivity|split;[exact AfterInvariant|split;[exact AfterReady|]]].
 exists output,decoded,handles;split;[exact Returned|split;[exact Decoded|split;[exact Meanings|split;[exact AfterSegment|split]]]].
 - exact(word_store_trans[71]%nat(heap s)(heap allocated)(heap after)Frame AfterFrame).
 - eapply work_prefix_trans;[exact Prefix|exact AfterPrefix|rewrite Header;lia].
Qed.
End AguaLInductiveMap.
Print Assumptions AguaLInductiveMap.inductive_map.
