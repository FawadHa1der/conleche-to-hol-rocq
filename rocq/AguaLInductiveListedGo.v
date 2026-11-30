(** Complete actual vi_listed_go flattens each parsed type's constructor-ID
    vector using vi_ids_go, preserving all earlier records and mapped words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveIdVector AguaLFrontInductiveNestedSource AguaLFrontInductiveRecTraversalSource AguaLInductiveTelescope
 AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLFrontInductiveVectorLifetime AguaLFrontInductiveListedCode AguaLInductiveListedIds.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveIdVector AguaLFrontInductiveNestedSource AguaLFrontInductiveRecTraversalSource AguaLInductiveTelescope
 AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLFrontInductiveVectorLifetime AguaLFrontInductiveListedCode AguaLInductiveListedIds.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveListedGo.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_listed_go{A}p(Inv:mem->Prop)(decode:nat->option A)(Meaning:mem->word->A->Prop):
 lookup p "vi_listed_go"=Some exactViListedGo->lookup p "vi_ids_go"=Some exactViIdsGo->
 lookup p "ifl_push"=Some(exactWorkPush 71 "ifl_alloc")->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 MapGetterCorrect p false Inv decode Meaning->
 (forall m final,WordStoreFrame[71]%nat m final->Inv m->Inv final)->
 (forall m final,Inv m->Inv final->WordStoreFrame[71]%nat m final->forall handle value,Meaning m handle value->Meaning final handle value)->
 forall fuel s base records start output prefix returned final,
 Inv(heap s)->WorkReady(heap s)71->WorkSegment(heap s)71 output prefix->TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"vi_listed_go"[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\Inv(heap final)/\WorkReady(heap final)71/\
 exists listed handles,Forall2(fun record values=>Forall2(fun id value=>decode id=Some value)(typeCtors record)values)(skipn start records)listed/\
 Forall2(Meaning(heap final))handles(List.concat listed)/\WorkSegment(heap final)71 output(prefix++handles)/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup IdsLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel;induction fuel as[|fuel IH];
 intros s base records start output prefix returned final Invariant Ready Segment Records CountBound StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViListedGo)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viListedGoBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]))in *.
   unfold viListedGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length records))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[exact Returned|split;[reflexivity|split;[exact Invariant|split;[exact Ready|]]]].
     exists[],[];rewrite(suffix_empty _ records start ltac:(lia)),app_nil_r;split;[constructor|split;[constructor|split;[exact Segment|split;[apply word_store_refl|apply work_prefix_refl]]]].
   + apply Z.leb_gt in Done;destruct(nth_error records start)as[record|]eqn:Current;[|apply nth_error_None in Current;lia].
     destruct(Records start record Current)as[Owned Stored].
     pose proof(Stored 1%nat ltac:(lia))as Ids;cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Ids.
     destruct Ids as[pointer[Pointer[Count Vector]]].
     change(readWord(heap s)(tier0 70)(add(typeAddress base start)(W 3))=pointer)in Pointer.
     cbn[setLoc heap locals initial localsInit nth Nat.eqb]in Body;rewrite type_address_word in Body.
     destruct(ld64(heap s)(tier0 70)(add(typeAddress base start)(W 3)))as[ptr|error]eqn:ReadPointer;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ ReadPointer)as Ptr;rewrite Pointer in Ptr;subst ptr.
     destruct(ld64(heap s)(tier0 70)(add(typeAddress base start)(W 4)))as[count|error]eqn:ReadCount;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ ReadCount)as Size;rewrite Count in Size;subst count.
     match type of Body with context[invoke ?program ?continuation "vi_ids_go" ?args ?state]=>
      destruct(invoke program continuation "vi_ids_go" args state)as[[values appended]|error]eqn:IdsCall end;cbn[bind]in Body;[|discriminate].
     match type of IdsCall with invoke _ _ _ _ ?state=_=>
      destruct(inductive_listed_ids p Inv decode Meaning IdsLookup PushLookup AllocLookup Getter InvFrame MeaningFrame fuel state pointer(typeCtors record)0 output prefix values appended Invariant Ready Segment Vector ltac:(unfold wordModulus;lia)IdsCall)
       as[Values[AppendLocals[AppendInvariant[AppendReady[decoded[handles[Decoded[Meanings[AppendSegment[AppendFrame AppendPrefix]]]]]]]]]]
     end;subst values.
     assert(Growth:U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap appended)(tier0 71)(W 0)))by(eapply segment_growth;[exact Segment|exact AppendSegment]).
     assert(Records':TypeVector(heap appended)base records)by(eapply type_vector_list_growth;[exact Records|exact AppendReady|exact Growth|exact AppendPrefix|exact AppendFrame]).
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AppendLocals in Body;cbn[setLoc initial heap locals localsInit nth Nat.eqb]in Body.
     rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_listed_go" ?args ?state]=>
      destruct(invoke program continuation "vi_listed_go" args state)as[[values after]|error]eqn:Recur end;cbn[bind]in Body;[|discriminate].
     match type of Recur with invoke _ _ _ _ ?state=_=>
      destruct(IH state base records(Datatypes.S start)output(prefix++handles)values after AppendInvariant AppendReady AppendSegment Records' CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Recur)
       as[Values[AfterLocals[AfterInvariant[AfterReady[rest[more[Rest[More[AfterSegment[AfterFrame AfterPrefix]]]]]]]]]]
     end;subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[exact Returned|split;[reflexivity|split;[exact AfterInvariant|split;[exact AfterReady|]]]].
     exists(decoded::rest),(handles++more);split.
     * rewrite(suffix_current _ records start record Current);constructor;assumption.
     * split.
       -- cbn[List.concat];apply Forall2_app;[|exact More].
          eapply forall2_frame;[|exact Meanings];intros h value HasMeaning.
          eapply MeaningFrame;[exact AppendInvariant|exact AfterInvariant|exact AfterFrame|exact HasMeaning].
       -- split;[rewrite app_assoc;exact AfterSegment|split].
          ++ eapply word_store_trans;[exact AppendFrame|exact AfterFrame].
          ++ eapply work_prefix_trans;[exact AppendPrefix|exact AfterPrefix|exact Growth].
Qed.
End AguaLInductiveListedGo.
Print Assumptions AguaLInductiveListedGo.inductive_listed_go.
