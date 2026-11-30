(** Complete actual vi_ids_go resolves constructor-name IDs through the real
    getter and appends their handles in source order, retaining the input IDs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsSegment AguaLFrontInductiveIdVector
 AguaLFrontInductiveNestedSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope
 AguaLFrontInductiveMapGetter AguaLFrontInductiveListedCode.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontSourcePayloadNatural AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveWorkSegment AguaLFrontInductiveWorkSegmentAppend AguaLFrontInductiveIdsSegment AguaLFrontInductiveIdVector
 AguaLFrontInductiveNestedSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope
 AguaLFrontInductiveMapGetter AguaLFrontInductiveListedCode.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveListedIds.
Local Opaque U W add eqb ld64 exec invoke.
Theorem inductive_listed_ids{A}p(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):
 lookup p "vi_ids_go"=Some exactViIdsGo->lookup p "ifl_push"=Some(exactWorkPush 71 "ifl_alloc")->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 MapGetterCorrect p false Inv decode Meaning->
 (forall m final,WordStoreFrame[71]%nat m final->Inv m->Inv final)->
 (forall m final,Inv m->Inv final->WordStoreFrame[71]%nat m final->forall handle value,Meaning m handle value->Meaning final handle value)->
 forall fuel s base ids start output prefix returned final,
 Inv(heap s)->WorkReady(heap s)71->WorkSegment(heap s)71 output prefix->IdVector(heap s)base ids->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"vi_ids_go"[base;W(Z.of_nat(List.length ids));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\Inv(heap final)/\WorkReady(heap final)71/\
 exists values handles,Forall2(fun id value=>decode id=Some value)(skipn start ids)values/\
 Forall2(Meaning(heap final))handles values/\WorkSegment(heap final)71 output(prefix++handles)/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel;induction fuel as[|fuel IH];
 intros s base ids start output prefix returned final Invariant Ready Segment Ids StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - pose proof Ids as[CountBound[IdReady[Block[Ranges Cells]]]].
   apply invoke_body with(fd:=exactViIdsGo)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viIdsGoBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length ids));W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length ids));W(Z.of_nat start)]))in *.
   unfold viIdsGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length ids))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[exact Returned|split;[reflexivity|split;[exact Invariant|split;[exact Ready|]]]].
     exists[],[];rewrite(suffix_empty _ ids start ltac:(lia)),app_nil_r;split;[constructor|split;[constructor|split;[exact Segment|split;[apply word_store_refl|apply work_prefix_refl]]]].
   + apply Z.leb_gt in Done;destruct(nth_error ids start)as[id|]eqn:Current;[|apply nth_error_None in Current;lia].
     cbn[initial heap locals localsInit nth]in Body.
     destruct(ld64(heap s)(tier0 71)(add base(W(Z.of_nat start))))as[raw|error]eqn:Read;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Raw;rewrite(Cells start id Current)in Raw;subst raw.
     assert(Natural:NaturalValue(W(Z.of_nat id))id).
     { apply natural_value_word;rewrite Forall_forall in Ranges;apply Ranges;eapply nth_error_In;exact Current. }
     destruct(invoke p(exec p fuel)"name_get"[W(Z.of_nat id)]initial)as[[getValues got]|error]eqn:Get;cbn[bind]in Body;[|discriminate].
     destruct(Getter fuel initial _ id getValues got Invariant Natural Get)
      as[Got[handle[value[GetValues[Decode HasMeaning]]]]];subst got getValues;cbn[bind setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     match type of Body with context[invoke ?program ?continuation "ifl_push" ?args ?state]=>
      destruct(invoke program continuation "ifl_push" args state)as[[pushValues pushed]|error]eqn:Push end;cbn[bind]in Body;[|discriminate].
     destruct(work_push_success p fuel "ifl_push" "ifl_alloc" 71(setLoc initial 3 handle)handle pushValues pushed PushLookup AllocLookup Ready Push)
      as[PushLocals[fresh[PushValues[Fresh[Header[Stored[Ready'[Frame Prefix]]]]]]]];subst pushValues.
     cbn[setLoc initial heap]in Fresh,Frame,Prefix,HasMeaning.
     assert(Growth:U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap pushed)(tier0 71)(W 0)))by(rewrite Header,Fresh;lia).
     assert(Invariant':Inv(heap pushed))by(eapply InvFrame;[exact Frame|exact Invariant]).
     assert(Ids':IdVector(heap pushed)base ids)by(eapply id_vector_retained;[exact Ids|exact Ready'|exact Growth|exact Prefix]).
     assert(Segment':WorkSegment(heap pushed)71 output(prefix++[handle])).
     { exact(work_segment_append(heap s)(heap pushed)71 output prefix fresh handle Ready Segment Fresh Header Stored Prefix). }
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite PushLocals in Body;cbn[setLoc initial heap locals localsInit nth Nat.eqb]in Body.
     rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_ids_go" ?args ?state]=>
      destruct(invoke program continuation "vi_ids_go" args state)as[[values after]|error]eqn:Recur end;cbn[bind]in Body;[|discriminate].
     match type of Recur with invoke _ _ _ _ ?state=_=>
      destruct(IH state base ids(Datatypes.S start)output(prefix++[handle])values after Invariant' Ready' Segment' Ids' ltac:(rewrite Nat2Z.inj_succ;lia)Recur)
       as[Values[AfterLocals[AfterInvariant[AfterReady[decoded[handles[Decoded[Meanings[AfterSegment[AfterFrame AfterPrefix]]]]]]]]]]
     end;subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     assert(Combined:WordStoreFrame[71]%nat(heap s)(heap after))by(eapply word_store_trans;[exact Frame|exact AfterFrame]).
     split;[exact Returned|split;[reflexivity|split;[exact AfterInvariant|split;[exact AfterReady|]]]].
     exists(value::decoded),(handle::handles);split.
     * rewrite(suffix_current _ ids start id Current);constructor;assumption.
     * split;[constructor;[eapply MeaningFrame;[exact Invariant|exact AfterInvariant|exact Combined|exact HasMeaning]|exact Meanings]|split].
       -- rewrite <-app_assoc in AfterSegment;cbn[app]in AfterSegment;exact AfterSegment.
       -- split;[exact Combined|eapply work_prefix_trans;[exact Prefix|exact AfterPrefix|exact Growth]].
Qed.
End AguaLInductiveListedIds.
Print Assumptions AguaLInductiveListedIds.inductive_listed_ids.
