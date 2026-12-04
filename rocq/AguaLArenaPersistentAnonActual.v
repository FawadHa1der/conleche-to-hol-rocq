(** Source-only F3 typed/physical anonymous bridge. A persistent miss has
    zero anonymous rows by ORIGINAL consP and live-view consistency. Thus
    the source's literal index zero agrees with the typed fresh successor.
    No scratch miss, off-image typed WF or final-store oracle is required. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaTable
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameStores AguaLArenaAnonCallObservation AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNamePromotionWF
 AguaLArenaTypedNamePersistentOps AguaLArenaTypedInternProjection AguaLArenaNameReflag
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaProtectedObservations AguaLArenaPersistentAnonExecution.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaTable
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameStores AguaLArenaAnonCallObservation AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNamePromotionWF
 AguaLArenaTypedNamePersistentOps AguaLArenaTypedInternProjection AguaLArenaNameReflag
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaProtectedObservations AguaLArenaPersistentAnonExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentAnonActual.

Theorem promotion_anon_miss_size hashes st rank :
 NPromotionWFAt hashes st rank -> nTableFind(nPers st)NAnonymous=None ->
 nTableSizeOf(nPers st)NAnonymous=0%nat.
Proof.
 intros WF Miss;unfold nTableSizeOf.
 destruct(nodes(nAnons(nPers st)))as[|a rest]eqn:Rows;[reflexivity|].
 assert(View:nStoreView st(@narrow NameKind 0 0 0)=Some NAnonymous).
 { change(option_map(fun _:unit=>NAnonymous)(nth_error(nodes(nAnons(nPers st)))0)=Some NAnonymous).
   rewrite Rows;reflexivity. }
 pose proof(proj2(n_promotion_cons_p hashes st rank WF NAnonymous(@narrow NameKind 0 0 0))
  (conj View eq_refl))as Hit.
 rewrite Miss in Hit;discriminate.
Qed.

Theorem promotion_anon_miss_fresh hashes st rank :
 NPromotionWFAt hashes st rank -> nTableFind(nPers st)NAnonymous=None ->
 nPersistentCapOK st NAnonymous /\
 nPersistentFresh st NAnonymous=decode(makeHandle(constructorSchema CAnon)(W 0)(W 0)) /\
 index(nPersistentFresh st NAnonymous)=0 /\ encode(nPersistentFresh st NAnonymous)=W 0.
Proof.
 intros WF Miss;pose proof(promotion_anon_miss_size hashes st rank WF Miss)as Size.
 assert(Cap:nPersistentCapOK st NAnonymous).
 { unfold nPersistentCapOK;rewrite Size;unfold nameIndexCap;cbn;lia. }
 split;[exact Cap|].
 unfold nPersistentFresh,nFreshHandle;rewrite Size;repeat split;reflexivity.
Qed.

Theorem promotion_anon_miss_successor hashes st rank :
 NPromotionWFAt hashes st rank -> nTableFind(nPers st)NAnonymous=None ->
 nPersistentInternChecked hashes st NAnonymous=
  Some(nPersistentFresh st NAnonymous,nPersistentAppend hashes st NAnonymous) /\
 nTableSizeOf(nPers(nPersistentAppend hashes st NAnonymous))NAnonymous=1%nat /\
 nTableCount(nPers(nPersistentAppend hashes st NAnonymous))=Datatypes.S(nTableCount(nPers st)).
Proof.
 intros WF Miss;pose proof(promotion_anon_miss_size hashes st rank WF Miss)as Size.
 split.
 - unfold nPersistentInternChecked;rewrite Miss,Size;reflexivity.
 - split;[|apply n_persistent_append_count].
   change(List.length(nodes(nAnons(nPers st))++[tt])=1%nat).
   rewrite app_length;change(nTableSizeOf(nPers st)NAnonymous+1=1)%nat;rewrite Size;reflexivity.
Qed.

Lemma promotion_anon_after_off_projection hashes st rank :
 NPromotionWFAt hashes st rank -> nTableFind(nPers st)NAnonymous=None ->
 anonAfter(nStoreGraph(nReflag st false))false(nStoreDerOfView hashes(nReflag st false)NAnonymous)=
 nStoreGraph(nStoreAppend hashes(nReflag st false)NAnonymous).
Proof.
 intros WF Miss;destruct(promotion_anon_miss_fresh hashes st rank WF Miss)as[Cap[Fresh[Index Encoded]]].
 unfold anonAfter,nStoreGraph,nStoreAppend,appendNameGraph.
 cbn[nReflag nPers nScr nScratchOn persistentNames scratchNames nameScratchOpen].
 rewrite anonymous_push_projection.
 change(NameGraph(pushNameRows(nTablesWords(nPers st))NodeAnon
  (nStoreDerOfView hashes(nReflag st false)NAnonymous)(decode(makeHandle(constructorSchema CAnon)(W 0)(W 0))))
  (nTablesWords(nScr st))false=
  NameGraph(pushNameRows(nTablesWords(nPers st))NodeAnon
  (nStoreDerOfView hashes(nReflag st false)NAnonymous)(nPersistentFresh st NAnonymous))
  (nTablesWords(nScr st))false).
 rewrite Fresh;reflexivity.
Qed.

Theorem promotion_anon_actual_off hashes st rank p fuel name findName pushName growth s values final :
 NPromotionWFAt hashes st rank -> NameStores(nStoreGraph(nReflag st false))(heap s) ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 exists h offAfter,values=[encode h] /\ locals final=locals s /\
 nStoreInternChecked hashes(nReflag st false)NAnonymous=Some(h,offAfter) /\
 NameStores(nStoreGraph offAfter)(heap final) /\ ConstructorFrame CAnon(heap s)(heap final).
Proof.
 intros WF Stores Find Push Lookup Run.
 destruct(anon_off_invoke_actual(nStoreGraph(nReflag st false))p fuel name findName pushName growth s values final
  (nStoreDerOfView hashes(nReflag st false)NAnonymous)Stores eq_refl Find Push Lookup Run)
  as[Locals[value[Values[Frame[Hit|PushOutcome]]]]].
 - destruct Hit as[h[Value[Hit Memory]]].
   change(find(fun _ _:unit=>true)(anonRows(nTablesWords(nPers st)))tt=Some h)in Hit.
   rewrite anonymous_find_projection in Hit.
   exists h,(nReflag st false);split;[rewrite <-Value;exact Values|split;[exact Locals|split]].
   + apply n_checked_hit;apply n_store_find_persistent;exact Hit.
   + split;[rewrite Memory;exact Stores|exact Frame].
 - destruct PushOutcome as[Miss[Value Post]].
   change(find(fun _ _:unit=>true)(anonRows(nTablesWords(nPers st)))tt=None)in Miss.
   rewrite anonymous_find_projection in Miss.
   destruct(promotion_anon_miss_fresh hashes st rank WF Miss)as[Cap[Fresh[Index Encoded]]].
   exists(nStoreFresh(nReflag st false)NAnonymous),(nStoreAppend hashes(nReflag st false)NAnonymous).
   split;[change(values=[encode(nPersistentFresh st NAnonymous)]);rewrite Encoded,<-Value;exact Values|].
   split;[exact Locals|split].
   + apply n_checked_miss;[|exact Cap].
     unfold nStoreFind;cbn[nReflag nPers nScratchOn];rewrite Miss;reflexivity.
   + split;[|exact Frame].
     rewrite(promotion_anon_after_off_projection hashes st rank WF Miss)in Post;exact Post.
Qed.

End AguaLArenaPersistentAnonActual.
Print Assumptions AguaLArenaPersistentAnonActual.promotion_anon_miss_size.
Print Assumptions AguaLArenaPersistentAnonActual.promotion_anon_miss_fresh.
Print Assumptions AguaLArenaPersistentAnonActual.promotion_anon_miss_successor.
Print Assumptions AguaLArenaPersistentAnonActual.promotion_anon_after_off_projection.
Print Assumptions AguaLArenaPersistentAnonActual.promotion_anon_actual_off.
