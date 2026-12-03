(** Concrete name-store result after the actual frontend ID-table write.
    The entire source NWFAt and physical NameStores/RSlice are retained.
    The AM equation is explicitly the embedded internNNode operation; it
    is not an identification of the whole frontend StateD interpreter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNameStringBytes
 AguaLArenaTypedState AguaLArenaTypedNameInternState AguaLFrontIdFrame
 AguaLFrontNameMeaning AguaLFrontTypedNameFrame AguaLTypedNameStringIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNameStringBytes
 AguaLArenaTypedState AguaLArenaTypedNameInternState AguaLFrontIdFrame
 AguaLFrontNameMeaning AguaLFrontTypedNameFrame AguaLTypedNameStringIntern.
Unset Implicit Arguments.
Module AguaLFrontTypedNameResult.

Record TypedNameApplied hashes st rank parent payload m h ns : Prop := MakeTypedNameApplied {
 applied_name_intern:nStoreIntern hashes st(NString parent payload)=(ns,h);
 applied_name_checked:nStoreInternChecked hashes st(NString parent payload)=Some(h,ns);
 applied_name_wf:NWFAt hashes ns(nInternRank st rank(NString parent payload));
 applied_name_numbers:NStoreNumbersFit ns;
 applied_name_strings:NStoreStringsValid ns;
 applied_name_stores:NameStores(nStoreGraph ns)m;
 applied_name_slices:NameStringSlices m;
 applied_name_view:nStoreView ns h=Some(NString parent payload);
 applied_name_derived:nStoreDerived ns h=nStoreDerOfView hashes st(NString parent payload);
 applied_name_denotation:nDenote ns h=option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 applied_name_heap:denoteMemorySyntaxName m(Datatypes.S(nNodeCount ns))(encode h)=
  option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 applied_name_semantics:exists parentName,nDenote st parent=Some parentName /\
  nDenote ns h=Some(Syntax.NStr parentName payload) /\
  denoteMemorySyntaxName m(Datatypes.S(nNodeCount ns))(encode h)=
   Some(Syntax.NStr parentName payload) /\ SourceNameStringsValid(Syntax.NStr parentName payload);
 applied_name_old_views:forall i v,nStoreView st i=Some v -> nStoreView ns i=Some v;
 applied_name_old_denotation:forall i,NLive st i -> nDenote ns i=nDenote st i;
 applied_name_scratch:nScratchOn ns=nScratchOn st
}.

Theorem typed_name_after_id hashes st rank parent payload state values middle h ns final :
 ConcreteStringIntern hashes st rank parent payload state values middle h ns ->
 FrontIdFrame(heap middle)final -> TypedNameApplied hashes st rank parent payload final h ns.
Proof.
 intros Result Frame.
 destruct Result as[Returned Locals Intern Checked WF Fits Strings Stores Slices View Derived
  Denote Heap Semantics Views Old Scratch InternFrame].
 pose proof(typed_id_name_stores(nStoreGraph ns)(heap middle)final Frame Stores)as AfterStores.
 pose proof(typed_id_name_slices(heap middle)final Frame Slices)as AfterSlices.
 pose proof(n_denote_memory ns final h Fits AfterStores)as AfterHeap;rewrite Denote in AfterHeap.
 constructor;try assumption.
 destruct Semantics as[parentName[Parent[Meaning[Memory Valid]]]].
 exists parentName;split;[exact Parent|split;[exact Meaning|split;[|exact Valid]]].
 rewrite AfterHeap,Parent;reflexivity.
Qed.

Theorem typed_applied_meaning hashes st rank parent payload m h ns parentName :
 TypedNameApplied hashes st rank parent payload m h ns -> nDenote st parent=Some parentName ->
 FrontNameMeaning m(encode h)(Syntax.NStr parentName payload).
Proof.
 intros Result Parent;exists(Datatypes.S(nNodeCount ns)).
 rewrite(applied_name_heap hashes st rank parent payload m h ns Result),Parent;reflexivity.
Qed.

Theorem typed_applied_am hashes a rank parent payload m h ns :
 TypedNameApplied hashes(eNames(arenaStore a))rank parent payload m h ns ->
 internNNode hashes(NString parent payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intro Result;rewrite intern_n_node_checked,
  (applied_name_checked hashes(eNames(arenaStore a))rank parent payload m h ns Result);reflexivity.
Qed.

End AguaLFrontTypedNameResult.
Print Assumptions AguaLFrontTypedNameResult.typed_name_after_id.
Print Assumptions AguaLFrontTypedNameResult.typed_applied_meaning.
Print Assumptions AguaLFrontTypedNameResult.typed_applied_am.
