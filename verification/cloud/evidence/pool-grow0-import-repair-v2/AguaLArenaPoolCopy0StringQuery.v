(** Source-only integration of the actual scratch pool_copy0 call with the
    valid string query and physical name context needed by promotion.
    The scratch-top bound is derived from the ORIGINAL live source slice.
    No final query, payload, growth, store relation or copy endpoint is a
    premise. Existing names remain in the same graph, including scratch
    names; this is not a scratch reset or persistent interner theorem.

    Pinned PromotePi.pc_cases supplies the copied low slice and frame;
    piNStr_rel transports its original words into piNStr_rel0. The present
    module covers that copy/query/name-context bridge only. Exact pi_nstr
    control flow, its flag bracket, the interner and full ArenaD remain
    separate obligations. Successful finite L execution is conditional;
    termination and sufficient fuel are not claimed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaPool
 AguaLArenaPoolPrefix AguaLArenaNameGraph AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPoolGrow0 AguaLArenaPoolCopy0Facts
 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaPool
 AguaLArenaPoolPrefix AguaLArenaNameGraph AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPoolGrow0 AguaLArenaPoolCopy0Facts
 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolCopy0StringQuery.
Local Opaque word byte U W.

(** Exact original UTF-8 payload, now at the derived persistent destination.
    Source-high is the copy branch's explicit upstream condition. In
    particular, no additional scratch-mode or post-copy validity premise
    is needed. The returned ScratchCopy0Result is a conclusion derived
    from the actual call, retaining its complete memory facts. *)
Theorem pool_copy0_literal_string_query p fuel state offset length payload values final :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap state) -> StringQuery(heap state)offset length payload ->
 1099511627776<=U offset ->
 invoke p(exec p fuel)"pool_copy0"[offset;length]state=Ok(values,final) ->
 locals final=locals state /\ values=[poolSavedTop(heap state)] /\
 U(poolSavedTop(heap state))<1099511627776 /\
 StringQuery(heap final)(poolSavedTop(heap state))length payload /\
 ScratchCopy0Result(heap state)offset length(heap final).
Proof.
 intros Copy Alloc Pool Query High Run.
 assert(Scratch:1099511627776<=U(poolTop(heap state))).
 { pose proof(proj1(proj1 Query))as Bound;pose proof(U_range length)as Range;lia. }
 destruct(pool_copy0_literal_scratch p fuel state offset length values final
   Copy Alloc Pool Scratch(proj1 Query)High Run)as[Locals[Returned Result]].
 pose proof(scratch_copy_new_slice _ _ _ _ Result)as Slice.
 assert(NewQuery:StringQuery(heap final)(poolSavedTop(heap state))length payload).
 { split;[exact(proj1 Slice)|split;[exact(proj1(proj2 Query))|]].
   rewrite(scratch_copy_words _ _ _ _ Result);exact(proj2(proj2 Query)). }
 split;[exact Locals|split;[exact Returned|split]].
 - exact(proj2 Slice eq_refl).
 - split;[exact NewQuery|exact Result].
Qed.

(** Copy preparation preserves the SAME complete physical name graph and
    every old string query. No full typed-name freshness invariant is
    introduced here: the copy has not yet interned a persistent duplicate.
    Initial NameStores and NameStringSlices are precisely the context
    consumed by the existing, independently scoped Grow0 frame theorem. *)
Theorem pool_copy0_literal_name_context graph p fuel state offset length payload values final :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap state) -> StringQuery(heap state)offset length payload ->
 1099511627776<=U offset ->
 NameStringSlices(heap state) -> NameStores graph(heap state) ->
 invoke p(exec p fuel)"pool_copy0"[offset;length]state=Ok(values,final) ->
 locals final=locals state /\ values=[poolSavedTop(heap state)] /\
 U(poolSavedTop(heap state))<1099511627776 /\
 StringQuery(heap final)(poolSavedTop(heap state))length payload /\
 NameStores graph(heap final) /\ NameStringSlices(heap final) /\
 (forall old count oldPayload,StringQuery(heap state)old count oldPayload ->
   StringQuery(heap final)old count oldPayload) /\
 ScratchCopy0Result(heap state)offset length(heap final).
Proof.
 intros Copy Alloc Pool Query High Slices Stores Run.
 destruct(pool_copy0_literal_string_query p fuel state offset length payload values final
   Copy Alloc Pool Query High Run)as[Locals[Returned[Low[NewQuery Result]]]].
 pose proof(scratch_copy_growth _ _ _ _ Result)as Growth.
 destruct(grow0_name_stores graph(heap state)(heap final)Pool Growth Slices Stores)
   as[AfterStores AfterSlices].
 split;[exact Locals|split;[exact Returned|split;[exact Low|split;[exact NewQuery|]]]].
 split;[exact AfterStores|split;[exact AfterSlices|split]].
 - intros old count oldPayload OldQuery.
   exact(grow0_string_query(heap state)(heap final)old count oldPayload Pool Growth OldQuery).
 - exact Result.
Qed.

End AguaLArenaPoolCopy0StringQuery.
Print Assumptions AguaLArenaPoolCopy0StringQuery.pool_copy0_literal_string_query.
Print Assumptions AguaLArenaPoolCopy0StringQuery.pool_copy0_literal_name_context.
