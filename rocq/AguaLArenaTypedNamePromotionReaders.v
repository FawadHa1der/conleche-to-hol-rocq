(** F5 source-only candidate: name-arm readers under the original typed
    store and the exact eleven-clause promotion invariant. The physical
    query is derived from stored bytes, explicit UTF-8 validity and live
    slices. No full WF on a flag-cleared store or recursive endpoint is
    assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import StringStorage X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNamePhysicalView AguaLArenaNameRecProjection
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaNameStringSlices
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionWF
 AguaLArenaNamePromotionReadback AguaLTypedNameStringQuery AguaLArenaPool
 AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameStores
 AguaLArenaNamePhysicalView AguaLArenaNameRecProjection AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLArenaNameStringSlices AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameStringBytes AguaLArenaTypedNameRank
 AguaLArenaTypedNamePromotionWF AguaLArenaNamePromotionReadback
 AguaLTypedNameStringQuery AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionReaders.
Local Opaque U W field count.

Theorem name_arm_typed_physical st m h node : NameStores(nStoreGraph st)m ->
 nStoreView st h=Some node -> physicalNameView m(encode h)=Some(nNodeWords node).
Proof.
 intros Stores View;apply(name_view_physical(nStoreGraph st)m(encode h)(nNodeWords node)).
 - exact(proj1 Stores).
 - rewrite n_store_encoded_view,View;reflexivity.
Qed.

Theorem name_arm_typed_read st m h node : NameStores(nStoreGraph st)m ->
 nStoreView st h=Some node ->
 U(encode h)<hmodulus /\ isWide h=false /\ U(handleTierWord(encode h))<2 /\
 (handleTierWord(encode h)<>W 0 -> readWord m(tier0 1)(W 1)<>W 0) /\
 handleTagWord arenaTagTable(encode h)=W(nameNodeTag(nNodeWords node)) /\
 handleTierWord(encode h)=W(tier h) /\
 handleIndexWord(encode h)=W(index h) /\
 NameArmRecord m(handleTierWord(encode h))(handleIndexWord(encode h))(nNodeWords node).
Proof.
 intros Stores View;pose proof(name_arm_physical_read m(encode h)(nNodeWords node)
  (name_arm_typed_physical st m h node Stores View))as Read.
 rewrite decode_encode in Read;exact Read.
Qed.

Theorem name_arm_string_query st m h parent payload : NameStores(nStoreGraph st)m ->
 NStoreStringsValid st -> NameStringSlices m ->
 nStoreView st h=Some(NString parent payload) ->
 let t:=handleTierWord(encode h) in let i:=handleIndexWord(encode h) in
 field(constructorSchema CStr)m t i(W 0)=encode parent /\
 StringQuery m(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2))payload.
Proof.
 intros Stores Valid Slices View;cbn zeta.
 destruct(name_arm_typed_read st m h(NString parent payload)Stores View)
  as[Fit[Shape[Tier[Open[Tag[ReadTier[ReadIndex[Inside[Parent Bytes]]]]]]]]].
 split;[exact Parent|apply(proj2(string_query_iff m _ _ payload))].
 split.
 - exact(proj1(Slices _ _ Tier Inside)).
 - split;[exact(n_store_string_valid st h parent payload Valid View)|exact Bytes].
Qed.

Theorem name_arm_number_read st m h parent number : NameStores(nStoreGraph st)m ->
 NStoreNumbersFit st -> nStoreView st h=Some(NNumber parent number) ->
 let t:=handleTierWord(encode h) in let i:=handleIndexWord(encode h) in
 field(constructorSchema CNum)m t i(W 0)=encode parent /\
 field(constructorSchema CNum)m t i(W 1)=W(Z.of_nat number) /\
 Z.to_nat(U(field(constructorSchema CNum)m t i(W 1)))=number.
Proof.
 intros Stores Fits View;cbn zeta.
 destruct(name_arm_typed_read st m h(NNumber parent number)Stores View)
  as[Fit[Shape[Tier[Open[Tag[ReadTier[ReadIndex[Inside[Parent Number]]]]]]]]].
 split;[exact Parent|split;[exact Number|rewrite Number]].
 apply name_number_word_roundtrip;exact(n_store_number_fits st h parent number Fits View).
Qed.

Theorem name_arm_string_child hashes st rank h parent payload :
 NPromotionWFAt hashes st rank -> nStoreView st h=Some(NString parent payload) ->
 NLive st parent /\ (rank parent<rank h)%nat /\
 (persistent h=true -> persistent parent=true).
Proof.
 intros WF View;apply(n_promotion_children hashes st rank WF h(NString parent payload)View parent).
 cbn[nChildren];left;reflexivity.
Qed.

Theorem name_arm_number_child hashes st rank h parent number :
 NPromotionWFAt hashes st rank -> nStoreView st h=Some(NNumber parent number) ->
 NLive st parent /\ (rank parent<rank h)%nat /\
 (persistent h=true -> persistent parent=true).
Proof.
 intros WF View;apply(n_promotion_children hashes st rank WF h(NNumber parent number)View parent).
 cbn[nChildren];left;reflexivity.
Qed.

(** Pure query transport, not a claim about any recursive execution.
    A later actual recursion proof must derive PoolSlKeep itself. The saved
    offset and length are retained; no post-recursion record reread occurs. *)
Theorem name_arm_saved_string_query st m later h parent payload :
 NameStores(nStoreGraph st)m -> NStoreStringsValid st -> NameStringSlices m ->
 nStoreView st h=Some(NString parent payload) -> PoolOK m -> PoolSlKeep m later ->
 StringQuery later
  (field(constructorSchema CStr)m(handleTierWord(encode h))(handleIndexWord(encode h))(W 1))
  (field(constructorSchema CStr)m(handleTierWord(encode h))(handleIndexWord(encode h))(W 2))payload.
Proof.
 intros Stores Valid Slices View Pool Keep.
 apply(slkeep_string_query m later _ _ payload Pool Keep).
 exact(proj2(name_arm_string_query st m h parent payload Stores Valid Slices View)).
Qed.

End AguaLArenaTypedNamePromotionReaders.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_typed_physical.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_typed_read.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_string_query.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_number_read.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_string_child.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_number_child.
Print Assumptions AguaLArenaTypedNamePromotionReaders.name_arm_saved_string_query.
