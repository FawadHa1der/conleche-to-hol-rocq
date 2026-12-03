(** Heap-only companion to the frozen nullary execution records.

    ZeroExecution.zero_memory uses canonicalMemoryLevelReader: its names
    come from memory but its level nodes come from lStoreGraph. For zero
    that expression does not inspect the heap. This module adds the missing
    heap-only conclusion by applying physical_level_syntax_readback to the
    actual derived zero_stores, then using the existing zero_memory field.
    The original records and their source files remain unchanged.

    denotePhysicalLevel takes no graph or supplied name reader. Both fuels
    below are the exact post-store canonical counts. No numeric-fit,
    successful name-readback, or additional name-store premise is needed
    for zero. Anonymous nanon_memory already is heap-only; the raw physical
    name view and denoteMemoryName results make that fact explicit here.
    These are heap-decoder theorems, not executed native x64 decoders. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaL AguaLArenaHandle
 AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNamePhysicalView
 AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLArenaNameStores
 AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelIntern AguaLArenaTypedLevelWFProjection AguaLArenaTypedStoreProjection
 AguaLTypedNullaryIntern.
Import ListNotations AguaL AguaLArenaHandle
 AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNamePhysicalView
 AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLArenaNameStores
 AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelIntern AguaLArenaTypedLevelWFProjection AguaLArenaTypedStoreProjection
 AguaLTypedNullaryIntern.
Unset Implicit Arguments.
Module AguaLTypedNullaryInternPhysical.

Theorem zero_heap_view hashes st rank s values final :
 ZeroExecution hashes st rank s values final ->
 physicalLevelView(heap final)(encode(zeroHandleTyped hashes st))=Some NodeZero.
Proof.
 intro Run;idtac "ZERO_VIEW_ENTER".
 rewrite(physical_level_view_stores(lStoreGraph(zeroAfterTyped hashes st))(heap final)
  (encode(zeroHandleTyped hashes st))(zero_stores hashes st rank s values final Run));idtac "ZERO_VIEW_PHYSICAL".
 rewrite(l_wf_encoded_view hashes(zeroAfterTyped hashes st)(lInternRank st rank LZeroView)
  (zeroHandleTyped hashes st)LZeroView
  (zero_wf hashes st rank s values final Run)(zero_view hashes st rank s values final Run));idtac "ZERO_VIEW_TYPED".
 reflexivity.
Qed.

Theorem zero_heap_denotation hashes st rank s values final :
 ZeroExecution hashes st rank s values final ->
 denotePhysicalLevel(heap final)(canonicalNameFuel(zeroAfterTyped hashes st))
  (canonicalLevelFuel(zeroAfterTyped hashes st))(encode(zeroHandleTyped hashes st))=Some Syntax.LZero.
Proof.
 intro Run;idtac "ZERO_DENOTATION_ENTER".
 rewrite(physical_level_syntax_readback(lStoreGraph(zeroAfterTyped hashes st))(heap final)
  (canonicalNameFuel(zeroAfterTyped hashes st))(zero_stores hashes st rank s values final Run));idtac "ZERO_DENOTATION_PHYSICAL".
 pose proof(zero_memory hashes st rank s values final Run)as Memory.
 unfold canonicalMemoryLevelReader in Memory.
 exact Memory.
 idtac "ZERO_DENOTATION_EXACT".
Qed.

Theorem zero_heap_returned hashes st rank s values final :
 ZeroExecution hashes st rank s values final ->
 exists w,values=[w] /\ physicalLevelView(heap final)w=Some NodeZero /\
 denotePhysicalLevel(heap final)(canonicalNameFuel(zeroAfterTyped hashes st))
  (canonicalLevelFuel(zeroAfterTyped hashes st))w=Some Syntax.LZero.
Proof.
 intro Run;idtac "ZERO_RETURN_ENTER";exists(encode(zeroHandleTyped hashes st));split.
 - exact(zero_values hashes st rank s values final Run).
 - split;[exact(zero_heap_view hashes st rank s values final Run)|
   exact(zero_heap_denotation hashes st rank s values final Run)].
Qed.

Theorem nanon_heap_view hashes st rank s values final :
 NAnonExecution hashes st rank s values final ->
 physicalNameView(heap final)(encode(nanonHandle hashes st))=Some NodeAnon.
Proof.
 intro Run;idtac "NANON_VIEW_ENTER".
 rewrite(name_view_readback(nStoreGraph(nanonAfter hashes st))(heap final)
  (encode(nanonHandle hashes st))(proj1(nanon_stores hashes st rank s values final Run)));idtac "NANON_VIEW_PHYSICAL".
 rewrite n_store_encoded_view,(nanon_view hashes st rank s values final Run);reflexivity.
Qed.

Theorem nanon_heap_raw_denotation hashes st rank s values final :
 NAnonExecution hashes st rank s values final ->
 denoteMemoryName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))
  (encode(nanonHandle hashes st))=Some NameAnon.
Proof.
 intro Run;idtac "NANON_RAW_ENTER";cbn[denoteMemoryName];rewrite(nanon_heap_view hashes st rank s values final Run);reflexivity.
Qed.

Theorem nanon_heap_denotation hashes st rank s values final :
 NAnonExecution hashes st rank s values final ->
 denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))
  (encode(nanonHandle hashes st))=Some Syntax.NAnon.
Proof. intro Run;exact(nanon_memory hashes st rank s values final Run). Qed.

Theorem nanon_heap_returned hashes st rank s values final :
 NAnonExecution hashes st rank s values final ->
 exists w,values=[w] /\ physicalNameView(heap final)w=Some NodeAnon /\
 denoteMemoryName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))w=Some NameAnon /\
 denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))w=Some Syntax.NAnon.
Proof.
 intro Run;exists(encode(nanonHandle hashes st));split.
 - exact(nanon_values hashes st rank s values final Run).
 - split;[exact(nanon_heap_view hashes st rank s values final Run)|split].
   + exact(nanon_heap_raw_denotation hashes st rank s values final Run).
   + exact(nanon_heap_denotation hashes st rank s values final Run).
Qed.

End AguaLTypedNullaryInternPhysical.
Print Assumptions AguaLTypedNullaryInternPhysical.zero_heap_returned.
Print Assumptions AguaLTypedNullaryInternPhysical.nanon_heap_returned.
