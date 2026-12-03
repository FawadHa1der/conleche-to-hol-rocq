(** Actual string-name finder calls, with exact whole-component comparison
    and real probe-index bounds, refine the concrete typed cons lookup.
    The basic finder equation needs the physical NameStores relation only;
    successful-view, derived-word and canonical denotation consequences use
    the complete NWFAt. String validity and RSlice are genuine additional
    representation invariants and are not inferred from NameStores alone.

    Physical FNV query/stored fingerprints are explicitly qualified below.
    They are never equated with opaque source String.hash/mixHash. No
    capacity, post-store, parent-denotation, or decoder correctness oracle
    is supplied. Allocating intern_nstr remains a separate obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax StringStorage X64Words AguaL
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaIndex
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
 AguaLArenaAppendStore AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRecord AguaLArenaNameStringMatch AguaLArenaNameStringRelation
 AguaLArenaNameStringSlices AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady
 AguaLArenaStringFindInvoke AguaLArenaStringFindLogical
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameStringBytes AguaLTypedNameStringProjection AguaLTypedNameStringQuery.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSchemaIndex AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
 AguaLArenaProbeIndexBounds AguaLArenaAppendStore AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRecord AguaLArenaNameStringMatch AguaLArenaNameStringRelation
 AguaLArenaNameStringSlices AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady
 AguaLArenaStringFindInvoke AguaLArenaStringFindLogical
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameStringBytes AguaLTypedNameStringProjection AguaLTypedNameStringQuery.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringFind.
Local Opaque U W AguaLArenaNameStringHash.nameStringHash.

Lemma string_physical_tier_bound scratch : U(stringPhysicalTier scratch)<2.
Proof. destruct scratch;reflexivity. Qed.

Lemma string_selected_view hashes st rank scratch parent payload h :
 NWFAt hashes st rank ->
 nTableFind(stringTypedTier st scratch)(NString parent payload)=Some h ->
 nStoreView st h=Some(NString parent payload).
Proof.
 intros WF Hit;destruct scratch.
 - exact(proj1(proj1(n_wf_cons_s hashes st rank WF(NString parent payload)h)Hit)).
 - exact(proj1(proj1(n_wf_cons_p hashes st rank WF(NString parent payload)h)Hit)).
Qed.

Lemma string_stores_tier st m scratch : NameStores(nStoreGraph st)m ->
 NameStringTier m(stringPhysicalTier scratch)(stringProjectedRows st scratch) /\
 TierLayout(constructorSchema CStr)m(stringPhysicalTier scratch).
Proof.
 intros[_[_[Store _]]].
 destruct Store as[_[_[P[S[L0 L1]]]]];destruct scratch;
 [exact(conj S L1)|exact(conj P L0)].
Qed.

Definition TypedStringFindResult st scratch parent payload values : Prop :=
 (exists i j d,values=[W 1;i;j;d] /\ U i<nodeCapacity(constructorSchema CStr) /\
  nTableFind(stringTypedTier st scratch)(NString parent payload)=
   Some(decode(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i))) \/
 (exists j d,values=[W 0;W 0;j;d] /\
  nTableFind(stringTypedTier st scratch)(NString parent payload)=None).

Lemma string_probe_bounds m tier tb pre offset length i j d :
 NameStringTier m tier tb -> TierLayout(constructorSchema CStr)m tier ->
 nameStringProbe m tier pre offset length=[W 1;i;j;d] ->
 U i<U(count(constructorSchema CStr)m tier) /\ U i<nodeCapacity(constructorSchema CStr).
Proof.
 intros Rel Layout Hit.
 exact(store_probe_hit_index_bounds(word*list nat)word NameKind(constructorSchema CStr)
  nameStrEq NameStringConsRecord nameStringStoredHash(fun m t i key=>key=nameStringStoredHash m t i)
  m tier tb(fun i=>nameStringMatchValue m tier i pre offset length
    (AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes m offset length)))false
  (AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes m offset length))
  (AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes m offset length))i j d Rel Layout Hit).
Qed.

Theorem string_find_actual st p fuel name matchName eqName s scratch parent offset length values final :
 NameStores(nStoreGraph st)(heap s) ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p name=Some(exactStringFind matchName) ->
 invoke p(exec p fuel)name[stringPhysicalTier scratch;encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap s)offset length)]s=
  Ok(values,final) ->
 final=s /\ TypedStringFindResult st scratch parent(namePoolBytes(heap s)offset length)values.
Proof.
 intros Stores Eq Match Lookup Run.
 destruct(string_stores_tier st(heap s)scratch Stores)as[Rel Layout].
 destruct(string_find_correct p name matchName eqName fuel s(stringPhysicalTier scratch)
  (stringProjectedRows st scratch)(encode parent)offset length values final
  Eq Match Lookup Rel Layout Run)as[State Result].
 destruct(string_find_invoke p name matchName eqName fuel s(stringPhysicalTier scratch)
  (encode parent)offset length
  (AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap s)offset length))
  values final Eq Match Lookup Run)as[Probe[Unchanged Nonempty]].
 rewrite string_find_probe_hash in Probe.
 split;[exact State|].
 destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]].
 - left;exists i,j,d;split;[exact Values|split].
   + exact(proj2(string_probe_bounds(heap s)(stringPhysicalTier scratch)
      (stringProjectedRows st scratch)(encode parent)offset length i j d Rel Layout
      (eq_trans(eq_sym Probe)Values))).
   + rewrite string_selected_find in Hit;exact Hit.
 - right;exists j,d;split;[exact Values|].
   rewrite string_selected_find in Miss;exact Miss.
Qed.

Theorem string_find_actual_query st p fuel name matchName eqName s scratch parent offset length payload values final :
 NameStores(nStoreGraph st)(heap s) -> StringQuery(heap s)offset length payload ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p name=Some(exactStringFind matchName) ->
 invoke p(exec p fuel)name[stringPhysicalTier scratch;encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)payload]s=Ok(values,final) ->
 final=s /\ TypedStringFindResult st scratch parent payload values.
Proof.
 intros Stores Query Eq Match Lookup Run.
 pose proof(string_query_bytes(heap s)offset length payload Query)as Bytes.
 assert(Call:invoke p(exec p fuel)name[stringPhysicalTier scratch;encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap s)offset length)]s=
  Ok(values,final))by(rewrite Bytes;exact Run).
 pose proof(string_find_actual st p fuel name matchName eqName s scratch parent offset length
  values final Stores Eq Match Lookup Call)as Result.
 rewrite Bytes in Result;exact Result.
Qed.

Theorem string_find_actual_raw st p fuel name matchName eqName s scratch pre offset length values final :
 NameStores(nStoreGraph st)(heap s) -> U pre<hmodulus ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p name=Some(exactStringFind matchName) ->
 invoke p(exec p fuel)name[stringPhysicalTier scratch;pre;offset;length;
  AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes(heap s)offset length)]s=Ok(values,final) ->
 final=s /\ TypedStringFindResult st scratch(@decode NameKind pre)(namePoolBytes(heap s)offset length)values.
Proof.
 intros Stores Pre Eq Match Lookup Run.
 apply(string_find_actual st p fuel name matchName eqName s scratch(@decode NameKind pre)
  offset length values final Stores Eq Match Lookup).
 rewrite(encode_decode NameKind pre Pre);exact Run.
Qed.

(** Full source record facts follow the actual cons relation and its row
    back-pointer, with the real index bound. NameStores alone does not
    supply RSlice or UTF-8 validity; these are explicit structural inputs. *)
Theorem string_hit_source_record hashes st rank m scratch parent payload i :
 NWFAt hashes st rank -> NameStores(nStoreGraph st)m ->
 NStoreStringsValid st -> NameStringSlices m -> U i<nodeCapacity(constructorSchema CStr) ->
 nTableFind(stringTypedTier st scratch)(NString parent payload)=
  Some(decode(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i)) ->
 SourceStringRecord m(stringPhysicalTier scratch)i parent payload.
Proof.
 intros WF Stores Valid Slices Bound Hit.
 pose proof(string_selected_view hashes st rank scratch parent payload
  (@decode NameKind(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i))WF Hit)as View.
 pose proof(n_store_string_valid st _ parent payload Valid View)as Payload.
 destruct(string_stores_tier st m scratch Stores)as[Rel Layout].
 destruct Rel as[Count[Capacity[Room[Records[Forward[Back Slots]]]]]].
 assert(Physical:find nameStrEq(stringProjectedRows st scratch)(encode parent,payload)=
  Some(decode(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i)))
  by(rewrite string_selected_find;exact Hit).
 pose proof(Back(encode parent,payload)_ Physical)as Row.
 rewrite(schema_handle_index NameKind(constructorSchema CStr)(stringPhysicalTier scratch)i
  (constructor_schema_wf CStr)(string_physical_tier_bound scratch)Bound)in Row.
 assert(Inside:U i<U(count(constructorSchema CStr)m(stringPhysicalTier scratch))).
 { apply Z.ltb_lt;exact(name_record_live(word*list nat)(nodes(stringProjectedRows st scratch))
    i(encode parent,payload)_(Count)Row). }
 split;[exact(Records i(encode parent,payload)Row)|split].
 - exact(Slices(stringPhysicalTier scratch)i(string_physical_tier_bound scratch)Inside).
 - exact Payload.
Qed.

Theorem string_find_hit_semantics hashes st rank p fuel name matchName eqName s scratch parent offset length i j d final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p name=Some(exactStringFind matchName) ->
 invoke p(exec p fuel)name[stringPhysicalTier scratch;encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap s)offset length)]s=
  Ok([W 1;i;j;d],final) ->
 let payload:=namePoolBytes(heap s)offset length in
 let value:=makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i in
 let h:=@decode NameKind value in
 final=s /\ U i<nodeCapacity(constructorSchema CStr) /\ value=encode h /\
 nStoreView st h=Some(NString parent payload) /\
 nStoreDerived st h=nStoreDerOfView hashes st(NString parent payload) /\
 nDenote st h=option_map(fun q=>Syntax.NStr q payload)(nDenote st parent) /\
 denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount st))value=
  option_map(fun q=>Syntax.NStr q payload)(nDenote st parent) /\
 exists semanticName,nDenote st h=Some semanticName.
Proof.
 intros WF Fits Stores Eq Match Lookup Run;cbn zeta.
 destruct(string_find_actual st p fuel name matchName eqName s scratch parent offset length
  [W 1;i;j;d]final Stores Eq Match Lookup Run)as[State Result].
 destruct Result as[[found[slot[distance[Values[Bound Hit]]]]]|[slot[distance[Values Miss]]]].
 - assert(Indices:found=i /\ slot=j /\ distance=d)by(inversion Values;auto).
   destruct Indices as[Found[Slot Distance]];subst found slot distance;subst final.
   pose proof(string_selected_view hashes st rank scratch parent(namePoolBytes(heap s)offset length)
    (@decode NameKind(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i))WF Hit)as View.
   assert(WordFit:U(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i)<hmodulus).
   { apply schema_handle_fit;[apply constructor_schema_wf|apply string_physical_tier_bound|exact Bound]. }
   assert(Encoded:makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i=
    encode(@decode NameKind(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i))).
   { symmetry;exact(encode_decode NameKind _ WordFit). }
   pose proof(n_wf_der_exact hashes st rank WF _ _ View)as Derived.
   pose proof(n_denote_unfold st rank _ _(n_wf_rank hashes st rank WF)View)as Denote.
   pose proof(n_denote_memory st(heap s)
    (@decode NameKind(makeHandle(constructorSchema CStr)(stringPhysicalTier scratch)i))Fits Stores)as Read.
   rewrite <-Encoded,Denote in Read.
   split;[reflexivity|split;[exact Bound|split;[exact Encoded|split;[exact View|]]]].
   split;[exact Derived|split;[exact Denote|split;[exact Read|]]].
   apply n_denote_live with(rank:=rank);[exact(n_wf_rank hashes st rank WF)|].
   exists(NString parent(namePoolBytes(heap s)offset length));exact View.
 - pose proof(f_equal(fun xs:list word=>hd(W 0)xs)Values)as Head.
   cbn[hd]in Head;exfalso;apply zero_one_distinct;symmetry;exact Head.
Qed.

End AguaLTypedNameStringFind.
Print Assumptions AguaLTypedNameStringFind.string_find_actual.
Print Assumptions AguaLTypedNameStringFind.string_find_actual_query.
Print Assumptions AguaLTypedNameStringFind.string_find_actual_raw.
Print Assumptions AguaLTypedNameStringFind.string_hit_source_record.
Print Assumptions AguaLTypedNameStringFind.string_find_hit_semantics.
