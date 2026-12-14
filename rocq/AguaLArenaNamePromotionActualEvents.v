(** F8 event normalization from the actual F7 path and initial physical
    representation. The exact typed branch, saved query and numeric roundtrip
    are conclusions. No recursive endpoint or successor frame is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaNameRecProjection AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleFields AguaLArenaLevelColumnCode AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePromotionReaders
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl
 AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionSavedCalls
 AguaLArenaNamePromotionActualReads.
Import ListNotations X64Words AguaL AguaLArenaNameRecProjection AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleFields AguaLArenaLevelColumnCode AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePromotionReaders
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl
 AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionSavedCalls
 AguaLArenaNamePromotionActualReads.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActualEvents.

Lemma pn_distinct_name_tags :
 eqb(W 0)(W 1)=false /\ eqb(W 0)(W 2)=false /\
 eqb(W 1)(W 0)=false /\ eqb(W 1)(W 2)=false /\
 eqb(W 2)(W 0)=false /\ eqb(W 2)(W 1)=false.
Proof. vm_compute;tauto. Qed.
Local Opaque U W eqb ld64 readWord.

Theorem pn_arm_typed_path p fuel st h state value final :
 NameStores(nStoreGraph st)(heap state) -> NLive st h -> locals state 1=encode h ->
 PNArmPath p fuel state value final ->
 exists ready,
 heap ready=heap state /\ locals ready 0=locals state 0 /\ locals ready 1=encode h /\
 locals ready 3=handleTierWord(encode h) /\ locals ready 4=handleIndexWord(encode h) /\
 match nStoreView st h with
 |Some NAnonymous=>PNAnonPath p fuel ready value final
 |Some(NString _ _)=>PNStringPath p fuel ready value final
 |Some(NNumber _ _)=>PNNumberPath p fuel ready value final
 |None=>False end.
Proof.
 intros Stores[node View]Handle[tag[tier[index[TagRun[TierRun[IndexRun[Width[Closed Branches]]]]]]]].
 pose proof(proj1(pn_arm_handle_expr_reads state tag TagRun))as Tag.
 rewrite Handle in Tag.
 change(Ok(handleTierWord(locals state 1))=Ok tier)in TierRun.
 change(Ok(handleIndexWord(locals state 1))=Ok index)in IndexRun.
 injection TierRun as Tier;injection IndexRun as Index.
 rewrite Handle in Tier,Index;subst tier index.
 destruct(name_arm_typed_read st(heap state)h node Stores View)
 as[Fit[Wide[Bound[Opened[TypedTag Rest]]]]].
 assert(TagValue:tag=W(nameNodeTag(nNodeWords node)))by(rewrite Tag;exact TypedTag).
 set(ready:=setLoc(setLoc(setLoc state 2 tag)3(handleTierWord(encode h)))
  4(handleIndexWord(encode h))).
 exists ready.
 destruct(pn_arm_ready_fields state tag(handleTierWord(encode h))(handleIndexWord(encode h)))
 as[Heap[Fuel[SameHandle[ReadyTier ReadyIndex]]]].
 split;[exact Heap|split;[exact Fuel|split;[exact(eq_trans SameHandle Handle)|]]].
 split;[exact ReadyTier|split;[exact ReadyIndex|rewrite View]].
 destruct pn_distinct_name_tags as[Z1[Z2[O0[O2[T0 T1]]]]].
 destruct node as[|parent payload|parent number];
  cbn[nNodeWords nameNodeTag]in TagValue;clear Tag;unfold ready in *;subst tag;
  rewrite ?eqb_refl,?Z1,?Z2,?O0,?O2,?T0,?T1 in Branches;
  destruct Branches as [[A Path]|[[A [B Path]]|[A [B [C Path]]]]];
  first [discriminate A|discriminate B|discriminate C|exact Path].
Qed.

Theorem pn_string_typed_calls p fuel st h parent payload state value final :
 NameStores(nStoreGraph st)(heap state) -> NStoreStringsValid st -> NameStringSlices(heap state) ->
 nStoreView st h=Some(NString parent payload) ->
 locals state 3=handleTierWord(encode h) -> locals state 4=handleIndexWord(encode h) ->
 PNStringPath p fuel state value final ->
 exists offset length childValues childMiddle internValues internMiddle,
 let saved:=setLoc(setLoc(setLoc state 5(encode parent))6 offset)7 length in
 let promoted:=setLocs childMiddle[5%nat]childValues in
 StringQuery(heap state)offset length payload /\
 invoke p(exec p fuel)"promote_n"[locals state 0;encode parent]saved=Ok(childValues,childMiddle) /\
 invoke p(exec p fuel)"pi_nstr"[hd(W 0)childValues;offset;length]promoted=Ok(internValues,internMiddle) /\
 value=hd(W 0)internValues /\ final=setLocs internMiddle[8%nat]internValues.
Proof.
 intros Stores Strings Slices View Tier Index Path.
 destruct(pn_string_saved_calls p fuel state value final Path)
 as[q[offset[length[childValues[childMiddle[internValues[internMiddle Events]]]]]]].
 cbn zeta in Events.
 destruct Events as[Parent[Offset[Length[Child[ChildLocals[PromotedFuel[SavedOffset[SavedLength
  [Intern[Value Final]]]]]]]]]].
 destruct(pn_arm_string_expr_reads st state h parent payload q offset length
  Stores Strings Slices View Tier Index Parent Offset Length)as[ParentValue Query].
 subst q;exists offset,length,childValues,childMiddle,internValues,internMiddle;cbn zeta.
 split;[exact Query|split;[exact Child|split;[exact Intern|split;assumption]]].
Qed.

Theorem pn_number_typed_calls p fuel st h parent number state value final :
 NameStores(nStoreGraph st)(heap state) -> NStoreNumbersFit st ->
 nStoreView st h=Some(NNumber parent number) ->
 locals state 3=handleTierWord(encode h) -> locals state 4=handleIndexWord(encode h) ->
 PNNumberPath p fuel state value final ->
 exists num childValues childMiddle internValues internMiddle,
 let saved:=setLoc(setLoc state 5(encode parent))6 num in
 let promoted:=setLocs childMiddle[5%nat]childValues in
 num=W(Z.of_nat number) /\ Z.to_nat(U num)=number /\
 invoke p(exec p fuel)"promote_n"[locals state 0;encode parent]saved=Ok(childValues,childMiddle) /\
 invoke p(exec p fuel)"pi_nnum"[hd(W 0)childValues;num]promoted=Ok(internValues,internMiddle) /\
 value=hd(W 0)internValues /\ final=setLocs internMiddle[8%nat]internValues.
Proof.
 intros Stores Fits View Tier Index Path.
 destruct(pn_number_saved_calls p fuel state value final Path)
 as[q[num[childValues[childMiddle[internValues[internMiddle Events]]]]]].
 cbn zeta in Events.
 destruct Events as[Parent[Number[Child[ChildLocals[PromotedFuel[SavedNumber[Intern[Value Final]]]]]]]].
 destruct(pn_arm_number_expr_reads st state h parent number q num
  Stores Fits View Tier Index Parent Number)as[ParentValue[NumberValue Roundtrip]].
 subst q;exists num,childValues,childMiddle,internValues,internMiddle;cbn zeta.
 split;[exact NumberValue|split;[exact Roundtrip|split;[exact Child|]]].
 split;[exact Intern|split;assumption].
Qed.

End AguaLArenaNamePromotionActualEvents.
Print Assumptions AguaLArenaNamePromotionActualEvents.pn_distinct_name_tags.
Print Assumptions AguaLArenaNamePromotionActualEvents.pn_arm_typed_path.
Print Assumptions AguaLArenaNamePromotionActualEvents.pn_string_typed_calls.
Print Assumptions AguaLArenaNamePromotionActualEvents.pn_number_typed_calls.
