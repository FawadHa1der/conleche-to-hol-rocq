(** Source-only exact typed checked result from all actual intern_nstr
    branches. Global typed misses follow the actual persistent/scratch
    probes. Strict miss capacity follows the resulting physical append.
    No post-store, capacity, hash, or semantic readback oracle is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLCoreGrowth AguaLArenaTable AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaStringFreshDenotation
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
 AguaLArenaStringInternCode AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLTypedNameStringProjection AguaLTypedNameStringQuery
 AguaLTypedNameStringInternModel AguaLTypedNameStringInternExecution.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLCoreGrowth AguaLArenaTable AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaStringFreshDenotation
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
 AguaLArenaStringInternCode AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLTypedNameStringProjection AguaLTypedNameStringQuery
 AguaLTypedNameStringInternModel AguaLTypedNameStringInternExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternActual.

Definition StringTypedPost hashes st parent payload value mf : Prop :=
 exists h ns,nStoreIntern hashes st(NString parent payload)=(ns,h) /\
 nStoreInternChecked hashes st(NString parent payload)=Some(h,ns) /\
 value=encode h /\ NameStores(nStoreGraph ns)mf.

Lemma string_find_persistent_projection st parent payload :
 find nameStrEq(strRows(persistentNames(nStoreGraph st)))(encode parent,payload)=
 nTableFind(nPers st)(NString parent payload).
Proof. apply string_table_find_projection. Qed.
Lemma string_find_scratch_projection st parent payload :
 find nameStrEq(strRows(scratchNames(nStoreGraph st)))(encode parent,payload)=
 nTableFind(nScr st)(NString parent payload).
Proof. apply string_table_find_projection. Qed.

Lemma string_hit_typed hashes st parent payload value m mf h :
 NameStores(nStoreGraph st)m -> nStoreFind st(NString parent payload)=Some h ->
 value=encode h -> mf=m -> StringTypedPost hashes st parent payload value mf.
Proof.
 intros Stores Hit Value Memory;exists h,st;split.
 - rewrite n_intern_find_equation,Hit;reflexivity.
 - split;[apply n_checked_hit;exact Hit|split;[exact Value|rewrite Memory;exact Stores]].
Qed.

Lemma string_miss_typed hashes st parent payload value m mf :
 NameStores(nStoreGraph st)m -> nStoreFind st(NString parent payload)=None ->
 value=makeHandle(constructorSchema CStr)(nameTierWord(nScratchOn st))
  (count(constructorSchema CStr)m(nameTierWord(nScratchOn st))) ->
 NameStores(stringAfter(nStoreGraph st)m(nScratchOn st)(encode parent)payload
  (nStoreDerOfView hashes st(NString parent payload)))mf ->
 StringTypedPost hashes st parent payload value mf.
Proof.
 intros Stores Miss Value ActualPost.
 pose proof(string_after_typed_capacity st m mf parent payload _ ActualPost)as Cap.
 pose proof(string_after_typed_projection hashes st m parent payload Stores Cap)as Projection.
 exists(nStoreFresh st(NString parent payload)),(nStoreAppend hashes st(NString parent payload));split.
 - rewrite n_intern_find_equation,Miss;reflexivity.
 - split;[exact(n_checked_miss hashes st(NString parent payload)Miss Cap)|split].
   + rewrite Value;exact(string_selected_fresh_word st m parent payload Stores Cap).
   + rewrite Projection in ActualPost;exact ActualPost.
Qed.

Theorem string_outcome_typed hashes st parent payload value m mf :
 NameStores(nStoreGraph st)m ->
 StringActualOutcome(nStoreGraph st)m(encode parent)payload
  (nStoreDerOfView hashes st(NString parent payload))value mf ->
 StringTypedPost hashes st parent payload value mf.
Proof.
 intros Stores Outcome;destruct Outcome as[Hit|[Scratch|Push]].
 - destruct Hit as[i[Value[Bound[Hit Memory]]]].
   rewrite string_find_persistent_projection in Hit;rewrite <-Value in Hit.
   assert(Encoded:value=encode(@decode NameKind value)).
   { symmetry;apply encode_decode;rewrite Value;apply schema_handle_fit;
      [apply constructor_schema_wf|reflexivity|exact Bound]. }
   apply string_hit_typed with(m:=m)(h:=@decode NameKind value);try assumption.
   apply n_store_find_persistent;exact Hit.
 - destruct Scratch as[MissP[On Branch]].
   rewrite string_find_persistent_projection in MissP.
   change(nScratchOn st=true)in On;destruct Branch as[Hit|Push].
   + destruct Hit as[i[Value[Bound[Hit Memory]]]].
     rewrite string_find_scratch_projection in Hit;rewrite <-Value in Hit.
     assert(Encoded:value=encode(@decode NameKind value)).
     { symmetry;apply encode_decode;rewrite Value;apply schema_handle_fit;
        [apply constructor_schema_wf|reflexivity|exact Bound]. }
     apply string_hit_typed with(m:=m)(h:=@decode NameKind value);try assumption.
     apply n_store_find_scratch;assumption.
   + destruct Push as[MissS[Value Post]].
     rewrite string_find_scratch_projection in MissS.
     apply string_miss_typed with(m:=m);try assumption.
     * unfold nStoreFind;rewrite MissP,On;exact MissS.
     * rewrite On;exact Value.
     * rewrite On;exact Post.
 - destruct Push as[MissP[Off[Value Post]]].
   rewrite string_find_persistent_projection in MissP;change(nScratchOn st=false)in Off.
   apply string_miss_typed with(m:=m);try assumption.
   + apply n_store_find_closed_miss;assumption.
   + rewrite Off;exact Value.
   + rewrite Off;exact Post.
Qed.

Theorem string_actual_typed hashes st parent payload p fuel name hashName findName matchName eqName pushName
 pb sb state offset length values final :
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) ->
 WordBases(constructorSchema CStr)pb sb ->
 lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
 lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 lookup p name=Some(exactStringIntern hashName findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,values=[encode h] /\ locals final=locals state /\
 nStoreIntern hashes st(NString parent payload)=(ns,h) /\
 nStoreInternChecked hashes st(NString parent payload)=Some(h,ns) /\
 NameStores(nStoreGraph ns)(heap final) /\ NameStringSlices(heap final) /\
 ConstructorFrame CStr(heap state)(heap final).
Proof.
 intros Stores Slices Query Offset Bases Hash Eq Match Find Push Lookup Run.
 destruct(string_invoke_actual(nStoreGraph st)p fuel name hashName findName matchName eqName pushName
  pb sb state(encode parent)offset length values final(nStoreDerOfView hashes st(NString parent payload))
  Stores Bases(proj1 Query)Offset Slices Hash Eq Match Find Push Lookup Run)
  as[Locals[value[Values[Frame[AfterSlices Outcome]]]]].
 rewrite(string_query_bytes(heap state)offset length payload Query)in Outcome.
 destruct(string_outcome_typed hashes st parent payload value(heap state)(heap final)Stores Outcome)
  as[h[ns[Intern[Checked[Value Post]]]]].
 exists h,ns;split;[rewrite <-Value;exact Values|split;[exact Locals|split;[exact Intern|]]].
 split;[exact Checked|split;[exact Post|split;assumption]].
Qed.

End AguaLTypedNameStringInternActual.
Print Assumptions AguaLTypedNameStringInternActual.string_outcome_typed.
Print Assumptions AguaLTypedNameStringInternActual.string_actual_typed.
