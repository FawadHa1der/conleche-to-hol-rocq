(** Complete actual vi_map_go execution constructs an ordered physical handle
    segment. Getter contracts are instantiated with the original checked name
    and expression getters by the concrete checker wrappers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveNestedSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveNestedSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveMapGo.
Local Opaque U W add mul eqb ld64 exec invoke viMapGet.
Theorem inductive_map_go{A}p expressions(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):
 lookup p "vi_map_go"=Some exactViMapGo->lookup p "ifl_push"=Some(exactWorkPush 71 "ifl_alloc")->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 MapGetterCorrect p expressions Inv decode Meaning->
 (forall m final,WordStoreFrame[71]%nat m final->Inv m->Inv final)->
 (forall m final,Inv m->Inv final->WordStoreFrame[71]%nat m final->forall handle value,Meaning m handle value->Meaning final handle value)->
 forall fuel s base stride offset ids start output prefix returned final,
 Inv(heap s)->WorkReady(heap s)71->WorkSegment(heap s)71 output prefix->MapFields(heap s)base stride offset ids->
 Z.of_nat(List.length ids)<wordModulus->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"vi_map_go"(viMapArgs base(List.length ids)stride offset expressions start)s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\Inv(heap final)/\WorkReady(heap final)71/\
 exists values handles,Forall2(fun id value=>decode id=Some value)(skipn start ids)values/\
 Forall2(Meaning(heap final))handles values/\WorkSegment(heap final)71 output(prefix++handles)/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel;induction fuel as[|fuel IH];
 intros s base stride offset ids start output prefix returned final Invariant Ready Segment Fields CountBound StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViMapGo)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viMapGoBody(State(heap s)(localsInit(viMapArgs base(List.length ids)stride offset expressions start)))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit(viMapArgs base(List.length ids)stride offset expressions start)))in *.
   unfold viMapGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial viMapArgs heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length ids))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[exact Returned|split;[reflexivity|split;[exact Invariant|split;[exact Ready|]]]].
     exists[],[];rewrite(suffix_empty _ ids start ltac:(lia)),app_nil_r;split;[constructor|split;[constructor|split;[exact Segment|split;[apply word_store_refl|apply work_prefix_refl]]]].
   + apply Z.leb_gt in Done;destruct(nth_error ids start)as[id|]eqn:Current;[|apply nth_error_None in Current;lia].
     destruct(step p(exec p fuel)viMapGet initial)as[[getSignal got]|error]eqn:Get;cbn[bind]in Body;[|discriminate].
     assert(Natural:NaturalValue(readWord(heap s)(tier0 70)(add(add base(mul stride(W(Z.of_nat start))))offset))id).
     { rewrite(proj2 Fields start id Current);apply natural_value_word;exact(map_field_bound _ _ _ _ _ _ _ Fields Current). }
     destruct(map_getter p expressions Inv decode Meaning Getter fuel initial id getSignal got Invariant eq_refl Natural Get)
      as[handle[value[Signal[Got[Decode HasMeaning]]]]];subst getSignal got;cbn[bind step evalE evalArgs setLoc heap locals Nat.eqb]in Body.
     match type of Body with context[invoke ?program ?continuation "ifl_push" ?args ?state]=>
      destruct(invoke program continuation "ifl_push" args state)as[[pushValues pushed]|error]eqn:Push end;cbn[bind]in Body;[|discriminate].
     destruct(work_push_success p fuel "ifl_push" "ifl_alloc" 71(setLoc initial 6 handle)handle pushValues pushed PushLookup AllocLookup Ready Push)
      as[PushLocals[fresh[PushValues[Fresh[Header[Stored[Ready'[Frame Prefix]]]]]]]];subst pushValues.
     cbn[setLoc initial heap]in Fresh,Frame,Prefix,HasMeaning.
     assert(Invariant':Inv(heap pushed))by(eapply InvFrame;[exact Frame|exact Invariant]).
     assert(Fields':MapFields(heap pushed)base stride offset ids)by(eapply map_fields_frame;[exact Frame|exact Fields]).
     assert(Segment':WorkSegment(heap pushed)71 output(prefix++[handle])).
     { exact(work_segment_append(heap s)(heap pushed)71 output prefix fresh handle Ready Segment Fresh Header Stored Prefix). }
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite PushLocals in Body;cbn[setLoc initial viMapArgs heap locals localsInit nth Nat.eqb]in Body.
     rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_map_go" ?args ?state]=>
      destruct(invoke program continuation "vi_map_go" args state)as[[values after]|error]eqn:Recur end;cbn[bind]in Body;[|discriminate].
     match type of Recur with invoke _ _ _ _ ?state=_=>
      destruct(IH state base stride offset ids(Datatypes.S start)output(prefix++[handle])values after Invariant' Ready' Segment' Fields' CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Recur)
       as[Values[AfterLocals[AfterInvariant[AfterReady[decoded[handles[Decoded[Meanings[AfterSegment[AfterFrame AfterPrefix]]]]]]]]]]
     end;subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     assert(Combined:WordStoreFrame[71]%nat(heap s)(heap after))by(eapply word_store_trans;[exact Frame|exact AfterFrame]).
     assert(Growth:U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap pushed)(tier0 71)(W 0)))by(rewrite Header,Fresh;lia).
     split;[exact Returned|split;[reflexivity|split;[exact AfterInvariant|split;[exact AfterReady|]]]].
     exists(value::decoded),(handle::handles);split.
     * rewrite(suffix_current _ ids start id Current);constructor;assumption.
     * split;[constructor;[eapply MeaningFrame;[exact Invariant|exact AfterInvariant|exact Combined|exact HasMeaning]|exact Meanings]|split].
       -- rewrite <-app_assoc in AfterSegment;cbn[app]in AfterSegment;exact AfterSegment.
       -- split;[exact Combined|eapply work_prefix_trans;[exact Prefix|exact AfterPrefix|exact Growth]].
Qed.
End AguaLInductiveMapGo.
Print Assumptions AguaLInductiveMapGo.inductive_map_go.
