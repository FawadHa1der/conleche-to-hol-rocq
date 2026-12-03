(** Actual four-branch execution determines the exact concrete typed
    checked result and complete physical NameStores. Numeric cons support
    comes from full pre-WF and real node fit. Strict miss capacity comes
    from the actual post tier; it is not an endpoint premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaWordInternModel AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberProjection AguaLTypedNameNumberInternModel
 AguaLTypedNameNumberInternExecution.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaWordInternModel AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberProjection AguaLTypedNameNumberInternModel
 AguaLTypedNameNumberInternExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberInternActual.

Definition NumberTypedPost hashes st parent num value mf : Prop :=
 exists h ns,nStoreIntern hashes st(numberQuery parent num)=(ns,h) /\
 nStoreInternChecked hashes st(numberQuery parent num)=Some(h,ns) /\
 value=encode h /\ NameStores(nStoreGraph ns)mf.

Lemma number_hit_typed hashes st parent num value m mf h :
 NameStores(nStoreGraph st)m -> nStoreFind st(numberQuery parent num)=Some h ->
 value=encode h -> mf=m -> NumberTypedPost hashes st parent num value mf.
Proof.
 intros Stores Hit Value Memory;exists h,st;split.
 - rewrite n_intern_find_equation,Hit;reflexivity.
 - split;[apply n_checked_hit;exact Hit|split;[exact Value|rewrite Memory;exact Stores]].
Qed.

Lemma number_miss_typed hashes st rank parent num value m mf :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 nStoreFind st(numberQuery parent num)=None ->
 value=makeHandle(constructorSchema CNum)(nameTierWord(nScratchOn st))
  (count(constructorSchema CNum)m(nameTierWord(nScratchOn st))) ->
 NameStores(numberAfter(nStoreGraph st)m(nScratchOn st)(encode parent)num
  (nStoreDerOfView hashes st(numberQuery parent num)))mf ->
 NumberTypedPost hashes st parent num value mf.
Proof.
 intros WF Fits Stores Miss Value ActualPost.
 pose proof(number_after_typed_capacity st m mf parent num _ ActualPost)as Cap.
 pose proof(number_after_typed_projection hashes st rank m parent num WF Fits Stores Cap)as Projection.
 exists(nStoreFresh st(numberQuery parent num)),(nStoreAppend hashes st(numberQuery parent num));split.
 - rewrite n_intern_find_equation,Miss;reflexivity.
 - split;[exact(n_checked_miss hashes st(numberQuery parent num)Miss Cap)|split].
   + rewrite Value;exact(number_selected_fresh_word st m parent num Stores Cap).
   + rewrite Projection in ActualPost;exact ActualPost.
Qed.

Theorem number_outcome_typed hashes st rank parent num value m mf :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 NumberActualOutcome(nStoreGraph st)m(encode parent)num
  (nStoreDerOfView hashes st(numberQuery parent num))value mf ->
 NumberTypedPost hashes st parent num value mf.
Proof.
 intros WF Fits Stores Outcome;destruct Outcome as[Hit|[Scratch|Push]].
 - destruct Hit as[i[Value[Bound[Hit Memory]]]].
   rewrite(number_find_persistent_word hashes st rank parent num WF Fits)in Hit.
   rewrite <-Value in Hit.
   assert(Encoded:value=encode(@decode NameKind value)).
   { symmetry;apply encode_decode;rewrite Value;apply schema_handle_fit;
      [apply constructor_schema_wf|reflexivity|exact Bound]. }
   apply number_hit_typed with(m:=m)(h:=@decode NameKind value);try assumption.
   apply n_store_find_persistent;exact Hit.
 - destruct Scratch as[MissP[On Branch]].
   rewrite(number_find_persistent_word hashes st rank parent num WF Fits)in MissP.
   change(nScratchOn st=true)in On;destruct Branch as[Hit|Push].
   + destruct Hit as[i[Value[Bound[Hit Memory]]]].
     rewrite(number_find_scratch_word hashes st rank parent num WF Fits)in Hit.
     rewrite <-Value in Hit.
     assert(Encoded:value=encode(@decode NameKind value)).
     { symmetry;apply encode_decode;rewrite Value;apply schema_handle_fit;
        [apply constructor_schema_wf|reflexivity|exact Bound]. }
     apply number_hit_typed with(m:=m)(h:=@decode NameKind value);try assumption.
     apply n_store_find_scratch;assumption.
   + destruct Push as[MissS[Value Post]].
     rewrite(number_find_scratch_word hashes st rank parent num WF Fits)in MissS.
     apply number_miss_typed with(rank:=rank)(m:=m);try assumption.
     * unfold nStoreFind,numberQuery;rewrite MissP,On;exact MissS.
     * rewrite On;exact Value.
     * rewrite On;exact Post.
 - destruct Push as[MissP[Off[Value Post]]].
   rewrite(number_find_persistent_word hashes st rank parent num WF Fits)in MissP.
   change(nScratchOn st=false)in Off.
   apply number_miss_typed with(rank:=rank)(m:=m);try assumption.
   + apply n_store_find_closed_miss;assumption.
   + rewrite Off;exact Value.
   + rewrite Off;exact Post.
Qed.

Theorem number_actual_typed hashes st rank parent num p fuel name findName pushName pb sb s values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 lookup p name=Some(exactNumberIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;num]s=Ok(values,final) ->
 exists h ns,values=[encode h] /\ locals final=locals s /\
 nStoreIntern hashes st(numberQuery parent num)=(ns,h) /\
 nStoreInternChecked hashes st(numberQuery parent num)=Some(h,ns) /\
 NameStores(nStoreGraph ns)(heap final) /\ ConstructorFrame CNum(heap s)(heap final).
Proof.
 intros WF Fits Stores Bases Find Push Lookup Run.
 destruct(number_invoke_actual(nStoreGraph st)p fuel name findName pushName pb sb s(encode parent)num
  values final(nStoreDerOfView hashes st(numberQuery parent num))Stores Bases Find Push Lookup Run)
  as[Locals[value[Values[Frame Outcome]]]].
 destruct(number_outcome_typed hashes st rank parent num value(heap s)(heap final)
  WF Fits Stores Outcome)as[h[ns[Intern[Checked[Value Post]]]]].
 exists h,ns;split;[rewrite <-Value;exact Values|split;[exact Locals|split;[exact Intern|]]].
 split;[exact Checked|split;assumption].
Qed.

End AguaLTypedNameNumberInternActual.
Print Assumptions AguaLTypedNameNumberInternActual.number_outcome_typed.
Print Assumptions AguaLTypedNameNumberInternActual.number_actual_typed.
