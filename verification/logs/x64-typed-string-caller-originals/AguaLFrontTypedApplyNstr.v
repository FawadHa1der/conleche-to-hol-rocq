(** Actual apply_nstr with full concrete name-store preservation. Every
    get/fresh/intern/put call and the UInt32 result guard is extracted from
    the executed body. The input query is supplied by the preceding actual
    writer in the apply_str companion; parent liveness is derived here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLStage AguaLBceState
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameStringBytes AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameStringQuery AguaLTypedNameStringIntern AguaLTypedNameStringInternLoaded
 AguaLFrontStringCode AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNatIds
 AguaLFrontNameTableFrame AguaLFrontTableStoreFrame AguaLFrontIdPoolBounded
 AguaLFrontTypedNameFrame AguaLFrontTypedNameResult
 AguaCheckerSourceProgram AguaCheckerFrontStringApply AguaCheckerFrontDecoded.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameStringBytes AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameStringQuery AguaLTypedNameStringIntern AguaLTypedNameStringInternLoaded
 AguaLFrontStringCode AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNatIds
 AguaLFrontNameTableFrame AguaLFrontTableStoreFrame AguaLFrontIdPoolBounded
 AguaLFrontTypedNameFrame AguaLFrontTypedNameResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTypedApplyNstr.
Local Opaque word byte U W AguaCheckerSourceProgram.

Record TypedNameEntry hashes st rank payload m i pre handles values q parent h ns : Prop := MakeTypedNameEntry {
 entry_parent_bound:U q<hmodulus;
 entry_parent_lookup:table_get values(wordId pre)=Some parent;
 entry_id_fresh:table_bound values(wordId i)=false;
 entry_parent_canonical:nDenote st(@decode NameKind q)=Some parent;
 entry_applied:TypedNameApplied hashes st rank(@decode NameKind q)payload m h ns;
 entry_table:FrontNameTable m((wordId i,encode h)::handles)((wordId i,Syntax.NStr parent payload)::values);
 entry_pool:PoolOK m;
 entry_mode:CoreModeOK m
}.

Theorem apply_nstr_body hashes st rank payload fuel state signal final handles values :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)(locals state 2)(locals state 3)payload ->
 PoolOK(heap state) -> CoreModeOK(heap state) -> FrontNameTable(heap state)handles values ->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put")state=Ok(signal,final) ->
 signal=Returned[W 0] /\ exists q parent h ns,
 TypedNameEntry hashes st rank payload(heap final)(locals state 0)(locals state 1)handles values q parent h ns.
Proof.
 intros WF Fits Strings Stores Slices Query Pool Mode Names Run.
 cbn[frontStringBody step evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_get"[locals state 1]state)
  as[[qvalues qs]|error]eqn:Get;cbn[bind]in Run;[|discriminate].
 destruct(checker_name_semantic_get fuel state(locals state 1)qvalues qs handles values Names Get)
  as[Same[q[parent[QV[QFits[Parent ParentMeaning]]]]]].
 assert(QBound:U q<hmodulus)by exact QFits.
 destruct(typed_parent_from_heap hashes st rank(heap state)q parent WF Fits Stores QBound ParentMeaning)
  as[Canonical Live].
 assert(Children:NViewOK st(NString(@decode NameKind q)payload)).
 { intros child Child;cbn[nChildren]in Child;destruct Child as[<-|Child];[exact Live|contradiction]. }
 subst qs qvalues;cbn[setLocs setLoc locals Nat.eqb hd tl]in Run.
 set(freshReady:=setLoc state 4 q)in *.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_fresh"[locals state 0]freshReady)
  as[[fvalues fs]|error]eqn:Fresh;cbn[bind]in Run;[|discriminate].
 destruct(checker_name_semantic_fresh fuel freshReady(locals state 0)fvalues fs handles values Names Fresh)
  as[FV[Same FreshId]].
 subst fs fvalues;cbn[setLocs setLoc locals Nat.eqb hd tl]in Run.
 set(internReady:=setLoc freshReady 5(W 0))in *.
 cbn[freshReady setLoc locals Nat.eqb]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [q;locals state 2;locals state 3]internReady)as[[ivalues ims]|error]eqn:Intern;cbn[bind]in Run;[|discriminate].
 destruct(intern_nstr_raw hashes st rank q payload fuel internReady(locals state 2)(locals state 3)ivalues ims
  WF Fits Strings Children Stores Slices Query
  (mode_slice_zero(heap state)(locals state 2)(locals state 3)Mode(proj1 Query))QBound Intern)
  as[h[ns Result]].
 pose proof(nstr_returned hashes st rank(@decode NameKind q)payload internReady ivalues ims h ns Result)as IV.
 pose proof(nstr_locals hashes st rank(@decode NameKind q)payload internReady ivalues ims h ns Result)as ILocals.
 pose proof(nstr_stores hashes st rank(@decode NameKind q)payload internReady ivalues ims h ns Result)as InternStores.
 pose proof(nstr_frame hashes st rank(@decode NameKind q)payload internReady ivalues ims h ns Result)as InternFrame.
 assert(InternNames:FrontNameTable(heap ims)handles values).
 { apply(front_name_table_frame(nStoreGraph st)(nStoreGraph ns)(heap state)(heap ims)handles values
    Stores InternStores).
   - apply typed_name_views_extend;exact(nstr_old_views hashes st rank(@decode NameKind q)payload
      internReady ivalues ims h ns Result).
   - exact(constructor_name_table_frame CStr(heap state)(heap ims)InternFrame).
   - exact Names. }
 assert(Meaning:FrontNameMeaning(heap ims)(encode h)(Syntax.NStr parent payload)).
 { exists(Datatypes.S(nNodeCount ns)).
   rewrite(nstr_heap hashes st rank(@decode NameKind q)payload internReady ivalues ims h ns Result),Canonical;reflexivity. }
 subst ivalues;cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalArgs evalCmp bind]in Run.
 destruct(U(W 4294967296)<=?U(encode h))eqn:Bound;cbn[step evalE bind]in Run;[discriminate|].
 apply Z.leb_gt in Bound;change(U(encode h)<4294967296)in Bound.
 cbn[setLoc locals Nat.eqb]in Run;rewrite ILocals in Run;
  cbn[internReady freshReady setLoc locals Nat.eqb hd tl]in Run.
 set(putReady:=setLoc ims 6(encode h))in *.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_put"
  [locals state 0;encode h]putReady)as[[pvalues ps]|error]eqn:Put;cbn[bind]in Run;[|discriminate].
 destruct(typed_name_put(nStoreGraph ns)fuel putReady(locals state 0)(encode h)(Syntax.NStr parent payload)
  pvalues ps handles values InternStores InternNames Meaning Bound Put)as[PV[PLocals[PutFrame FinalNames]]].
 pose proof(typed_name_after_id hashes st rank(@decode NameKind q)payload internReady[encode h]ims h ns
  (heap ps)Result PutFrame)as Applied.
 pose proof(front_id_pool_ok(heap ims)(heap ps)PutFrame
  (protected_pool_ok CStr(heap state)(heap ims)InternFrame Pool))as FinalPool.
 pose proof(typed_id_mode(heap ims)(heap ps)PutFrame
  (typed_constructor_mode CStr(heap state)(heap ims)InternFrame Mode))as FinalMode.
 injection Run as Signal Output;subst signal final.
 split;[reflexivity|exists q,parent,h,ns;constructor;assumption].
Qed.

Theorem apply_nstr hashes st rank payload fuel state i pre offset length returned final handles values :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)offset length payload -> PoolOK(heap state) -> CoreModeOK(heap state) ->
 FrontNameTable(heap state)handles values ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nstr"
  [i;pre;offset;length]state=Ok(returned,final) ->
 returned=[W 0] /\ locals final=locals state /\ exists q parent h ns,
 TypedNameEntry hashes st rank payload(heap final)i pre handles values q parent h ns.
Proof.
 intros WF Fits Strings Stores Slices Query Pool Mode Names Run.
 apply invoke_body with(fd:=exactFrontString "name_get" "name_fresh" "intern_nstr" "name_put")in Run;
  [|exact checker_apply_nstr_lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put")
  (AguaL.State(heap state)(localsInit[i;pre;offset;length]))=Ok(r,last))in Body.
 destruct(apply_nstr_body hashes st rank payload fuel(AguaL.State(heap state)(localsInit[i;pre;offset;length]))
  r last handles values WF Fits Strings Stores Slices Query Pool Mode Names Body)as[Signal Post].
 subst r final;cbn[retVal]in Values;split;[exact Values|split;[reflexivity|exact Post]].
Qed.

Theorem typed_entry_am hashes a rank payload m i pre handles values q parent h ns :
 TypedNameEntry hashes(eNames(arenaStore a))rank payload m i pre handles values q parent h ns ->
 internNNode hashes(NString(@decode NameKind q)payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intro Entry;apply typed_applied_am with(rank:=rank)(m:=m).
 exact(entry_applied hashes(eNames(arenaStore a))rank payload m i pre handles values q parent h ns Entry).
Qed.

End AguaLFrontTypedApplyNstr.
Print Assumptions AguaLFrontTypedApplyNstr.apply_nstr_body.
Print Assumptions AguaLFrontTypedApplyNstr.apply_nstr.
Print Assumptions AguaLFrontTypedApplyNstr.typed_entry_am.
