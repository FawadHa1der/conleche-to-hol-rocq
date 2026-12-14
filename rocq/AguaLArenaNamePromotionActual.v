(** F8 source candidate: paired partial correctness of the actual literal
    promote_n and pn_arm calls. Induction is on interpreter fuel with every
    program, initial state, typed store, memo and source fuel generalized.
    Recursive successful events come only from F7; semantic and physical
    endpoints are conclusions of the smaller-fuel induction hypotheses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleFields AguaLArenaLevelColumnCode AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLTypedNameStringQuery AguaLArenaNameLiveSliceFrame
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays AguaLTypedNameNumberInternModel
 AguaLArenaTypedNamePromotionReaders AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoSound
 AguaLArenaMemoLayout AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionControl
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionOuterTrace
 AguaLArenaNamePromotionSavedCalls AguaLArenaNamePromotionActualReads
 AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualEvents.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleFields AguaLArenaLevelColumnCode AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLTypedNameStringQuery AguaLArenaNameLiveSliceFrame
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays AguaLTypedNameNumberInternModel
 AguaLArenaTypedNamePromotionReaders AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoSound
 AguaLArenaMemoLayout AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionControl
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionOuterTrace
 AguaLArenaNamePromotionSavedCalls AguaLArenaNamePromotionActualReads
 AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualEvents.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActual.
Local Opaque U W eqb invoke nPersistentInternChecked.

Definition PNOuterCorrect totalFuel : Prop :=
 forall hashes p growth st rank memo h f state values final,
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
 invoke p(exec p totalFuel)"promote_n"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.

Definition PNArmCorrect totalFuel : Prop :=
 forall hashes p growth st rank memo h f state values final,
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
 invoke p(exec p totalFuel)"pn_arm"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteArmChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.

Theorem pn_actual_pair : forall totalFuel,PNOuterCorrect totalFuel /\ PNArmCorrect totalFuel.
Proof.
 induction totalFuel as[|fuel IH].
 - split.
   + intros hashes p growth st rank memo h f state values final Code Context Live Run.
     destruct(promote_n_finite_decomposition p O state f(encode h)values final
      (pn_code_outer p growth Code)(pn_code_put p growth Code)Run)
     as[Locals[rest[value[last[Impossible Tail]]]]];discriminate Impossible.
   + intros hashes p growth st rank memo h f state values final Code Context Live Run.
     destruct(pn_arm_finite_decomposition p O state f(encode h)values final
      (pn_code_arm p growth Code)Run)
     as[Locals[rest[value[last[Impossible Tail]]]]];discriminate Impossible.
 - destruct IH as[OuterIH ArmIH];split.
   + intros hashes p growth st rank memo h f state values final Code Initial Live Run.
     pose proof Initial as[WF Fits Strings Stores Slices Pool Physical Sound].
     pose proof(pn_code_find p growth Code)as FindLookup.
     pose proof(pn_code_put p growth Code)as PutLookup.
     destruct(promote_n_finite_decomposition p(Datatypes.S fuel)state f(encode h)values final
      (pn_code_outer p growth Code)PutLookup Run)
     as[Locals[rest[value[last[Fuel[Values[Final[Path[SourceNonzero[Predecessor NatPredecessor]]]]]]]]]].
     injection Fuel as SameFuel;subst rest.
     set(start:=State(heap state)(localsInit[f;encode h])).
     change(PNOuterPath p fuel start value last)in Path.
     destruct Path as[Guard[PersistentCase|[ScratchCase[foundValues[foundMiddle[FindCall Cases]]]]]].
     * destruct PersistentCase as[Tier[Value Last]].
       change(eqb(handleTierWord(encode h))(W 0)=true)in Tier.
       rewrite(pn_tier_test_persistent st(heap state)h Stores Live)in Tier.
       assert(Computed:nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(memo,h,st)).
       { rewrite NatPredecessor,n_promote_succ_arm,Tier;reflexivity. }
       assert(Returned:values=[encode h])by(rewrite Values,Value;reflexivity).
       assert(Memory:PNPhysical(heap state)st memo(heap final)).
       { rewrite Final,Last;cbn[heap];exact(pn_physical_initial hashes st rank memo(heap state)Initial). }
       destruct(pn_actual_from_outer hashes(Z.to_nat(U f))st rank memo h state values final memo h st
        Initial Live Computed Returned Locals Memory)as[afterRank Post].
       exists memo,h,st,afterRank;split;assumption.
     * change(eqb(handleTierWord(encode h))(W 0)=false)in ScratchCase.
       rewrite(pn_tier_test_persistent st(heap state)h Stores Live)in ScratchCase.
       pose proof(proj1 FindCall)as FindRun.
       change(invoke p(exec p fuel)"pn_find"[encode h;W 0]start=Ok(foundValues,foundMiddle))in FindRun.
       destruct(pn_find_actual p fuel start h foundValues foundMiddle memo FindLookup Physical FindRun)
       as[Middle[slot[steps[Miss|Hit]]]].
       -- destruct Miss as[Shape Miss];subst foundMiddle foundValues.
          set(found:=setLocs start[2%nat;3%nat;4%nat][W 0;slot;steps]);fold found in Cases.
          destruct Cases as[[Impossible[Read Last]]|[Zero MissPath]].
          ++ unfold found in Impossible;cbn[setLocs setLoc locals Nat.eqb]in Impossible.
             rewrite eqb_refl in Impossible;discriminate.
          ++ destruct(pn_second_probe_saved_call p fuel found value last MissPath)
             as[armValues[armMiddle[probeValues[probeMiddle[putValues[putMiddle Events]]]]]].
             cbn zeta in Events;destruct Events as[ArmRun[ProbeRun[PutRun[PutPath[Value Last]]]]].
             change(invoke p(exec p fuel)"pn_arm"[sub f(W 1);encode h]found=Ok(armValues,armMiddle))in ArmRun.
             assert(FoundContext:PNContext hashes st rank memo(heap found))by exact Initial.
             destruct(ArmIH hashes p growth st rank memo h(sub f(W 1))found armValues armMiddle
              Code FoundContext Live ArmRun)
             as[armMemo[result[after[armRank[ArmComputed ArmPost]]]]].
             pose proof(pn_actual_values hashes st rank h found armValues armMiddle armMemo result after armRank ArmPost)
              as ArmValues.
             pose proof(pn_actual_physical hashes st rank h found armValues armMiddle armMemo result after armRank ArmPost)
              as ArmMemory.
             set(armed:=setLocs armMiddle[5%nat]armValues).
             change(invoke p(exec p fuel)"pn_find"[encode h;W 0]armed=Ok(probeValues,probeMiddle))in ProbeRun.
             change(invoke p(exec p fuel)"pn_put"
              [encode h;W 0;hd(W 0)armValues;hd(W 0)probeValues;hd(W 0)(tl probeValues)]
              (setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues)=Ok(putValues,putMiddle))in PutRun.
             assert(Head:hd(W 0)armValues=encode result)by(rewrite ArmValues;reflexivity).
             rewrite Head in PutRun.
             assert(ArmedMemory:PNPhysical(heap state)after armMemo(heap armed)).
             { unfold armed;rewrite pn_heap_set_locs;exact ArmMemory. }
             destruct(pn_assigned_put_physical(heap state)after armMemo p fuel fuel armed h result
              probeValues probeMiddle putValues putMiddle FindLookup PutLookup ArmedMemory ProbeRun PutRun)
             as[PutValues[PutLocals PutMemory]].
             assert(Computed:nPromoteChecked hashes(Z.to_nat(U f))memo st h=
              Some(namePromotionMemoBind armMemo h result,result,after)).
             { rewrite NatPredecessor,n_promote_succ_arm,ScratchCase,Miss,ArmComputed;reflexivity. }
             assert(Returned:values=[encode result])by(rewrite Values,Value,Head;reflexivity).
             assert(Memory:PNPhysical(heap state)after(namePromotionMemoBind armMemo h result)(heap final)).
             { rewrite Final,Last;cbn[heap];rewrite ?pn_heap_set_locs;exact PutMemory. }
             destruct(pn_actual_from_outer hashes(Z.to_nat(U f))st rank memo h state values final
              (namePromotionMemoBind armMemo h result)result after Initial Live Computed Returned Locals Memory)
             as[afterRank Post].
             exists(namePromotionMemoBind armMemo h result),result,after,afterRank;split;assumption.
       -- destruct Hit as[Shape[result[Hit Encoded]]];subst foundMiddle foundValues.
          set(found:=setLocs start[2%nat;3%nat;4%nat][W 1;slot;steps]);fold found in Cases.
          destruct Cases as[[Nonzero[Read Last]]|[Impossible MissPath]].
          ++ pose proof(pn_memo_value_expr_read found value Read)as Value.
             change(value=memoValue namePromotionMemoSchema(heap start)slot)in Value.
             rewrite Encoded in Value.
             assert(Computed:nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(memo,result,st)).
             { rewrite NatPredecessor,n_promote_succ_arm,ScratchCase,Hit;reflexivity. }
             assert(Returned:values=[encode result])by(rewrite Values,Value;reflexivity).
             assert(Memory:PNPhysical(heap state)st memo(heap final)).
             { rewrite Final,Last;cbn[heap];rewrite ?pn_heap_set_locs;
                exact(pn_physical_initial hashes st rank memo(heap state)Initial). }
             destruct(pn_actual_from_outer hashes(Z.to_nat(U f))st rank memo h state values final memo result st
              Initial Live Computed Returned Locals Memory)as[afterRank Post].
             exists memo,result,st,afterRank;split;assumption.
          ++ unfold found in Impossible;cbn[setLocs setLoc locals Nat.eqb]in Impossible.
             change(eqb(W 1)(W 0)=true)in Impossible.
             destruct pn_distinct_name_tags as[Z1[Z2[O0 Rest]]];rewrite O0 in Impossible;discriminate.
   + intros hashes p growth st rank memo h f state values final Code Initial Live Run.
     pose proof Initial as[WF Fits Strings Stores Slices Pool Physical Sound].
     destruct(pn_arm_finite_decomposition p(Datatypes.S fuel)state f(encode h)values final
      (pn_code_arm p growth Code)Run)
     as[Locals[rest[value[last[Fuel[Values[Final Path]]]]]]].
     injection Fuel as SameFuel;subst rest.
     set(start:=State(heap state)(localsInit[f;encode h])).
     change(PNArmPath p fuel start value last)in Path.
     destruct(pn_arm_typed_path p fuel st h start value last Stores Live eq_refl Path)
     as[ready[Heap[ReadyFuel[ReadyHandle[ReadyTier[ReadyIndex TypedPath]]]]]].
     change(heap ready=heap state)in Heap;change(locals ready 0=f)in ReadyFuel.
     assert(ReadyContext:PNContext hashes st rank memo(heap ready))by(rewrite Heap;exact Initial).
     assert(ReadyStores:NameStores(nStoreGraph st)(heap ready))by(rewrite Heap;exact Stores).
     pose proof Live as[node View];rewrite View in TypedPath;destruct node as[|parent payload|parent number].
     * destruct TypedPath as[Count[internValues[internMiddle[Call[Value Last]]]]].
       destruct(pn_anon_context_success hashes st rank memo p growth fuel ready internValues internMiddle
        Code ReadyContext(proj1 Call))as[result[after InternPost]].
       pose proof(pn_interner_values hashes st rank memo NAnonymous ready internValues internMiddle result after InternPost)
        as InternValues.
       pose proof(pn_interner_checked hashes st rank memo NAnonymous ready internValues internMiddle result after InternPost)
        as Checked.
       pose proof(pn_physical_interner hashes st rank memo NAnonymous ready internValues internMiddle result after InternPost)
        as InternMemory.
       assert(Computed:nPromoteArmChecked hashes(Z.to_nat(U f))memo st h=Some(memo,result,after)).
       { unfold nPromoteArmChecked;rewrite View;unfold nPromoteArmFinish;rewrite Checked;reflexivity. }
       assert(Returned:values=[encode result])by(rewrite Values,Value,InternValues;reflexivity).
       assert(Memory:PNPhysical(heap state)after memo(heap final)).
       { rewrite Final,Last;cbn[heap];rewrite ?pn_heap_set_locs;rewrite <-Heap;exact InternMemory. }
       destruct(pn_actual_from_arm hashes(Z.to_nat(U f))st rank memo h state values final memo result after
        Initial Live Computed Returned Locals Memory)as[afterRank Post].
       exists memo,result,after,afterRank;split;assumption.
     * assert(ReadySlices:NameStringSlices(heap ready))by(rewrite Heap;exact Slices).
       destruct(pn_string_typed_calls p fuel st h parent payload ready value last
        ReadyStores Strings ReadySlices View ReadyTier ReadyIndex TypedPath)
       as[offset[length[childValues[childMiddle[internValues[internMiddle Events]]]]]].
       cbn zeta in Events;destruct Events as[Query[ChildRun[InternRun[Value Last]]]].
       set(saved:=setLoc(setLoc(setLoc ready 5(encode parent))6 offset)7 length).
       change(invoke p(exec p fuel)"promote_n"[locals ready 0;encode parent]saved=Ok(childValues,childMiddle))in ChildRun.
       rewrite ReadyFuel in ChildRun.
       assert(SavedContext:PNContext hashes st rank memo(heap saved))by exact ReadyContext.
       pose proof(proj1(name_arm_string_child hashes st rank h parent payload WF View))as ParentLive.
       destruct(OuterIH hashes p growth st rank memo parent f saved childValues childMiddle
        Code SavedContext ParentLive ChildRun)
       as[middleMemo[promoted[middle[middleRank[ChildComputed ChildPost]]]]].
       pose proof(pn_actual_values hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as ChildValues.
       pose proof(pn_actual_context hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as MiddleContext.
       pose proof(pn_actual_physical hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as ChildMemory.
       destruct(pn_actual_semantic hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning].
       set(promotedState:=setLocs childMiddle[5%nat]childValues).
       assert(PromotedContext:PNContext hashes middle middleRank middleMemo(heap promotedState)).
       { unfold promotedState;rewrite pn_heap_set_locs;exact MiddleContext. }
       assert(QueryAfter:StringQuery(heap promotedState)offset length payload).
       { unfold promotedState;rewrite pn_heap_set_locs.
         exact(slkeep_string_query(heap saved)(heap childMiddle)offset length payload
          (pn_context_pool hashes st rank memo(heap saved)SavedContext)
          (pn_physical_keep(heap saved)middle middleMemo(heap childMiddle)ChildMemory)Query). }
       assert(ChildHead:hd(W 0)childValues=encode promoted)by(rewrite ChildValues;reflexivity).
       rewrite ChildHead in InternRun.
       destruct(pn_string_context_success hashes middle middleRank middleMemo promoted payload p growth fuel
        promotedState offset length internValues internMiddle Code PromotedContext PromotedLive PromotedPersistent QueryAfter InternRun)
       as[result[after InternPost]].
       pose proof(pn_interner_values hashes middle middleRank middleMemo(NString promoted payload)
        promotedState internValues internMiddle result after InternPost)as InternValues.
       pose proof(pn_interner_checked hashes middle middleRank middleMemo(NString promoted payload)
        promotedState internValues internMiddle result after InternPost)as Checked.
       pose proof(pn_physical_interner hashes middle middleRank middleMemo(NString promoted payload)
        promotedState internValues internMiddle result after InternPost)as InternMemory.
       unfold promotedState in InternMemory;rewrite pn_heap_set_locs in InternMemory.
       pose proof(pn_physical_trans(heap saved)(heap childMiddle)(heap internMiddle)
        middle middleMemo after middleMemo ChildMemory InternMemory)as WholeMemory.
       assert(Computed:nPromoteArmChecked hashes(Z.to_nat(U f))memo st h=Some(middleMemo,result,after)).
       { unfold nPromoteArmChecked;rewrite View,ChildComputed;unfold nPromoteArmFinish;rewrite Checked;reflexivity. }
       assert(Returned:values=[encode result])by(rewrite Values,Value,InternValues;reflexivity).
       assert(Memory:PNPhysical(heap state)after middleMemo(heap final)).
       { rewrite Final,Last;cbn[heap];rewrite ?pn_heap_set_locs;rewrite <-Heap;exact WholeMemory. }
       destruct(pn_actual_from_arm hashes(Z.to_nat(U f))st rank memo h state values final middleMemo result after
        Initial Live Computed Returned Locals Memory)as[afterRank Post].
       exists middleMemo,result,after,afterRank;split;assumption.
     * destruct(pn_number_typed_calls p fuel st h parent number ready value last
        ReadyStores Fits View ReadyTier ReadyIndex TypedPath)
       as[num[childValues[childMiddle[internValues[internMiddle Events]]]]].
       cbn zeta in Events;destruct Events as[NumberWord[Roundtrip[ChildRun[InternRun[Value Last]]]]].
       set(saved:=setLoc(setLoc ready 5(encode parent))6 num).
       change(invoke p(exec p fuel)"promote_n"[locals ready 0;encode parent]saved=Ok(childValues,childMiddle))in ChildRun.
       rewrite ReadyFuel in ChildRun.
       assert(SavedContext:PNContext hashes st rank memo(heap saved))by exact ReadyContext.
       pose proof(proj1(name_arm_number_child hashes st rank h parent number WF View))as ParentLive.
       destruct(OuterIH hashes p growth st rank memo parent f saved childValues childMiddle
        Code SavedContext ParentLive ChildRun)
       as[middleMemo[promoted[middle[middleRank[ChildComputed ChildPost]]]]].
       pose proof(pn_actual_values hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as ChildValues.
       pose proof(pn_actual_context hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as MiddleContext.
       pose proof(pn_actual_physical hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as ChildMemory.
       destruct(pn_actual_semantic hashes st rank parent saved childValues childMiddle middleMemo promoted middle middleRank ChildPost)
        as[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning].
       set(promotedState:=setLocs childMiddle[5%nat]childValues).
       assert(PromotedContext:PNContext hashes middle middleRank middleMemo(heap promotedState)).
       { unfold promotedState;rewrite pn_heap_set_locs;exact MiddleContext. }
       assert(ChildHead:hd(W 0)childValues=encode promoted)by(rewrite ChildValues;reflexivity).
       rewrite ChildHead in InternRun.
       destruct(pn_number_context_success hashes middle middleRank middleMemo promoted num p growth fuel
        promotedState internValues internMiddle Code PromotedContext PromotedLive PromotedPersistent InternRun)
       as[result[after InternPost]].
       pose proof(pn_interner_values hashes middle middleRank middleMemo(numberQuery promoted num)
        promotedState internValues internMiddle result after InternPost)as InternValues.
       pose proof(pn_interner_checked hashes middle middleRank middleMemo(numberQuery promoted num)
        promotedState internValues internMiddle result after InternPost)as Checked.
       pose proof(pn_physical_interner hashes middle middleRank middleMemo(numberQuery promoted num)
        promotedState internValues internMiddle result after InternPost)as InternMemory.
       unfold numberQuery in Checked;rewrite Roundtrip in Checked.
       unfold promotedState in InternMemory;rewrite pn_heap_set_locs in InternMemory.
       pose proof(pn_physical_trans(heap saved)(heap childMiddle)(heap internMiddle)
        middle middleMemo after middleMemo ChildMemory InternMemory)as WholeMemory.
       assert(Computed:nPromoteArmChecked hashes(Z.to_nat(U f))memo st h=Some(middleMemo,result,after)).
       { unfold nPromoteArmChecked;rewrite View,ChildComputed;unfold nPromoteArmFinish;rewrite Checked;reflexivity. }
       assert(Returned:values=[encode result])by(rewrite Values,Value,InternValues;reflexivity).
       assert(Memory:PNPhysical(heap state)after middleMemo(heap final)).
       { rewrite Final,Last;cbn[heap];rewrite ?pn_heap_set_locs;rewrite <-Heap;exact WholeMemory. }
       destruct(pn_actual_from_arm hashes(Z.to_nat(U f))st rank memo h state values final middleMemo result after
        Initial Live Computed Returned Locals Memory)as[afterRank Post].
       exists middleMemo,result,after,afterRank;split;assumption.
Qed.

End AguaLArenaNamePromotionActual.
Print Assumptions AguaLArenaNamePromotionActual.pn_actual_pair.
