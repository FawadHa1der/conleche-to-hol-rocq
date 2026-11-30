(** Complete original vi_listed allocates the actual flattened name vector
    and derives its returned size from the final physical workspace header. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveTypeVector AguaLFrontInductiveMapGetter AguaLFrontInductiveMapSource AguaLFrontInductiveVectorLifetime
 AguaLFrontInductiveListedCode AguaLFrontInductiveListedSource AguaLInductiveListedGo.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveTypeVector AguaLFrontInductiveMapGetter AguaLFrontInductiveMapSource AguaLFrontInductiveVectorLifetime
 AguaLFrontInductiveListedCode AguaLFrontInductiveListedSource AguaLInductiveListedGo.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveListed.
Local Opaque U W add sub mul eqb ld64 exec invoke.
Theorem inductive_listed{A}p(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):
 lookup p "vi_listed"=Some exactViListed->lookup p "vi_listed_go"=Some exactViListedGo->lookup p "vi_ids_go"=Some exactViIdsGo->
 lookup p "ifl_push"=Some(exactWorkPush 71 "ifl_alloc")->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 MapGetterCorrect p false Inv decode Meaning->
 (forall m final,WordStoreFrame[71]%nat m final->Inv m->Inv final)->
 (forall m final,Inv m->Inv final->WordStoreFrame[71]%nat m final->forall handle value,Meaning m handle value->Meaning final handle value)->
 forall fuel s base records returned final,
 Inv(heap s)->WorkReady(heap s)71->TypeVector(heap s)base records->Z.of_nat(List.length records)<wordModulus->
 invoke p(exec p fuel)"vi_listed"[base;W(Z.of_nat(List.length records))]s=Ok(returned,final)->
 locals final=locals s/\Inv(heap final)/\WorkReady(heap final)71/\
 U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap final)(tier0 71)(W 0))/\
 exists output listed handles,U output=U(readWord(heap s)(tier0 71)(W 0))+1/\returned=[output;W(Z.of_nat(List.length(List.concat listed)))]/\
 Forall2(fun record values=>Forall2(fun id value=>decode id=Some value)(typeCtors record)values)records listed/\
 Forall2(Meaning(heap final))handles(List.concat listed)/\WorkSegment(heap final)71 output handles/\
 Z.of_nat(List.length(List.concat listed))<wordModulus/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup GoLookup IdsLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel s base records returned final Invariant Ready Records CountBound Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViListed)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)viListedBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length records))]))=Ok(signal,last))in Body.
 set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length records))]))in *.
 unfold viListedBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
 destruct(invoke p(exec p fuel)"ifl_alloc"[W 0]initial)as[[allocatedValues allocated]|error]eqn:Allocate;cbn[bind]in Body;[|discriminate].
 destruct(work_alloc_ready_execution p fuel "ifl_alloc" 71 initial(W 0)allocatedValues allocated AllocLookup Ready Allocate)
  as[AllocateLocals[output[AllocateValues[Base[Header[Ready'[Frame Prefix]]]]]]];subst allocatedValues.
 change(U(W 0))with 0 in Header;rewrite Z.add_0_r in Header;cbn[initial heap]in Base,Header,Frame,Prefix.
 assert(Invariant':Inv(heap allocated))by(eapply InvFrame;[exact Frame|exact Invariant]).
 assert(Records':TypeVector(heap allocated)base records)by(eapply type_vector_list_growth;[exact Records|exact Ready'|rewrite Header;lia|exact Prefix|exact Frame]).
 assert(Segment:WorkSegment(heap allocated)71 output[]).
 { apply work_segment_empty;rewrite Header;exact Base. }
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 match type of Body with context[invoke ?program ?continuation "vi_listed_go" ?args ?state]=>
  destruct(invoke program continuation "vi_listed_go" args state)as[[values after]|error]eqn:Call end;cbn[bind]in Body;[|discriminate].
 match type of Call with invoke _ _ _ _ ?state=_=>
  destruct(inductive_listed_go p Inv decode Meaning GoLookup IdsLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel state base records 0 output[]values after Invariant' Ready' Segment Records' CountBound ltac:(unfold wordModulus;lia)Call)
  as[Values[AfterLocals[AfterInvariant[AfterReady[listed[handles[Decoded[Meanings[AfterSegment[AfterFrame AfterPrefix]]]]]]]]]]
 end;subst values.
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AfterLocals in Body;cbn[setLoc heap locals Nat.eqb]in Body;try rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 destruct(ld64(heap after)(tier0 71)(W 0))as[top|error]eqn:ReadTop;cbn[bind]in Body;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ ReadTop)as Top;subst top.
 cbn[setLoc heap locals Nat.eqb]in Body;try rewrite AfterLocals in Body;cbn[setLoc heap locals Nat.eqb]in Body;try rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 rewrite(segment_return_count(heap after)output handles AfterReady AfterSegment)in Body.
 pose proof(paired_length _ _ _ Meanings)as Length;rewrite Length in Body.
 injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
 assert(Growth:U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap after)(tier0 71)(W 0))).
 { pose proof AfterSegment as[_[Count _]];cbn[app]in Count;rewrite Base in Count;lia. }
 split;[reflexivity|split;[exact AfterInvariant|split;[exact AfterReady|split;[exact Growth|]]]].
 exists output,listed,handles;split;[exact Base|split;[exact Returned|split;[exact Decoded|split;[exact Meanings|split;[exact AfterSegment|split]]]]].
 - rewrite <-Length;exact(work_segment_length _ _ _ _ AfterReady AfterSegment).
 - split.
   + exact(word_store_trans[71]%nat(heap s)(heap allocated)(heap after)Frame AfterFrame).
   + eapply work_prefix_trans;[exact Prefix|exact AfterPrefix|rewrite Header;lia].
Qed.
End AguaLInductiveListed.
Print Assumptions AguaLInductiveListed.inductive_listed.
