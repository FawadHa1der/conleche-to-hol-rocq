(** Actual numeric-name finder calls connected to the full concrete
    NStore. Both stored-key and query-key numeric bounds are derived.
    The real probe index bound is retained before constructing a handle;
    equality of 32-bit decodings alone would not prove exact returned words.

    Hit semantics follow full NWFAt and genuine heap-only canonical name
    readback from the incoming NameStores. No post-store, graph-decoder,
    parent-denotation, or physical-FNV/abstract-hash equation is assumed.
    This module proves finder calls; allocating intern_nnum misses and its
    complete physical/AM endpoint are separate remaining work. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaAppendStore
 AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameNumberRelation AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaAppendStore
 AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameNumberRelation AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberFind.
Local Opaque U W.

Definition numberTypedTier (st:NStore) (scratch:bool) := if scratch then nScr st else nPers st.
Definition numberPhysicalTier (scratch:bool) := if scratch then W 1 else W 0.
Definition numberProjectedRows (st:NStore) (scratch:bool) := numRows(nTablesWords(numberTypedTier st scratch)).

Lemma number_selected_find hashes st rank scratch parent num :
 NWFAt hashes st rank -> NStoreNumbersFit st ->
 find pairEq(numberProjectedRows st scratch)(encode parent,num)=
 nTableFind(numberTypedTier st scratch)(NNumber parent(Z.to_nat(U num))).
Proof.
 intros WF Fits;destruct scratch.
 - exact(number_find_scratch_word hashes st rank parent num WF Fits).
 - exact(number_find_persistent_word hashes st rank parent num WF Fits).
Qed.
Lemma number_selected_view hashes st rank scratch parent num h :
 NWFAt hashes st rank ->
 nTableFind(numberTypedTier st scratch)(NNumber parent(Z.to_nat(U num)))=Some h ->
 nStoreView st h=Some(NNumber parent(Z.to_nat(U num))).
Proof.
 intros WF Hit;destruct scratch.
 - exact(proj1(proj1(n_wf_cons_s hashes st rank WF(NNumber parent(Z.to_nat(U num)))h)Hit)).
 - exact(proj1(proj1(n_wf_cons_p hashes st rank WF(NNumber parent(Z.to_nat(U num)))h)Hit)).
Qed.
Lemma number_stores_tier st m scratch : NameStores(nStoreGraph st)m ->
 NameNumberTier m(numberPhysicalTier scratch)(numberProjectedRows st scratch) /\
 TierLayout(constructorSchema CNum)m(numberPhysicalTier scratch).
Proof.
 intros[_[_[_ Store]]].
 destruct Store as[_[_[P[S[L0 L1]]]]];destruct scratch;
 [exact(conj S L1)|exact(conj P L0)].
Qed.

Definition TypedNumberFindResult st scratch parent num values : Prop :=
 (exists i j d,values=[W 1;i;j;d] /\ U i<nodeCapacity(constructorSchema CNum) /\
  nTableFind(numberTypedTier st scratch)(NNumber parent(Z.to_nat(U num)))=
   Some(decode(makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i))) \/
 (exists j d,values=[W 0;W 0;j;d] /\
  nTableFind(numberTypedTier st scratch)(NNumber parent(Z.to_nat(U num)))=None).

Theorem number_find_actual hashes st rank p fuel name s scratch parent num values final :
 NWFAt hashes st rank -> NStoreNumbersFit st ->
 lookup p name=Some exactNumberFind ->
 NameNumberTier(heap s)(numberPhysicalTier scratch)(numberProjectedRows st scratch) ->
 TierLayout(constructorSchema CNum)(heap s)(numberPhysicalTier scratch) ->
 invoke p(exec p fuel)name[numberPhysicalTier scratch;encode parent;num;fnvPair(encode parent)num]s=
  Ok(values,final) ->
 final=s /\ TypedNumberFindResult st scratch parent num values.
Proof.
 intros WF Fits Lookup Rel Layout Run.
 destruct(number_find_correct p name fuel s(numberPhysicalTier scratch)(numberProjectedRows st scratch)
  (encode parent)num values final Lookup Rel Layout Run)as[State Result].
 destruct(number_find_invoke p name fuel s(numberPhysicalTier scratch)(encode parent)num
  (fnvPair(encode parent)num)values final Lookup Run)as[Probe[Unchanged Nonempty]].
 change(values=nameNumberProbe(heap s)(numberPhysicalTier scratch)(encode parent)num)in Probe.
 split;[exact State|].
 destruct Result as[[i[j[d[Values Hit]]]]|[j[d[Values Miss]]]].
 - left;exists i,j,d;split;[exact Values|split].
   + pose proof(proj2(store_probe_hit_index_bounds(word*word)word NameKind(constructorSchema CNum)
      pairEq NameNumberRecord nameNumberHash(fun m t i key=>key=nameNumberHash m t i)
      (heap s)(numberPhysicalTier scratch)(numberProjectedRows st scratch)
      (nameNumberMatch(heap s)(numberPhysicalTier scratch)(encode parent)num)false
      (fnvPair(encode parent)num)(fnvPair(encode parent)num)i j d Rel Layout
      (eq_trans(eq_sym Probe)Values)))as Bound.
     exact Bound.
   + rewrite(number_selected_find hashes st rank scratch parent num WF Fits)in Hit;exact Hit.
 - right;exists j,d;split;[exact Values|].
   rewrite(number_selected_find hashes st rank scratch parent num WF Fits)in Miss;exact Miss.
Qed.

Theorem number_find_actual_stores hashes st rank p fuel name s scratch parent num values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 lookup p name=Some exactNumberFind ->
 invoke p(exec p fuel)name[numberPhysicalTier scratch;encode parent;num;fnvPair(encode parent)num]s=
  Ok(values,final) ->
 final=s /\ TypedNumberFindResult st scratch parent num values.
Proof.
 intros WF Fits Stores Lookup Run.
 destruct(number_stores_tier st(heap s)scratch Stores)as[Rel Layout].
 exact(number_find_actual hashes st rank p fuel name s scratch parent num values final
  WF Fits Lookup Rel Layout Run).
Qed.

Theorem number_find_actual_raw hashes st rank p fuel name s scratch pre num values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 U pre<hmodulus -> lookup p name=Some exactNumberFind ->
 invoke p(exec p fuel)name[numberPhysicalTier scratch;pre;num;fnvPair pre num]s=Ok(values,final) ->
 final=s /\ TypedNumberFindResult st scratch(@decode NameKind pre)num values.
Proof.
 intros WF Fits Stores Pre Lookup Run.
 assert(Call:invoke p(exec p fuel)name[numberPhysicalTier scratch;encode(@decode NameKind pre);num;
  fnvPair(encode(@decode NameKind pre))num]s=Ok(values,final)).
 { rewrite(encode_decode NameKind pre Pre);exact Run. }
 exact(number_find_actual_stores hashes st rank p fuel name s scratch(@decode NameKind pre)num
  values final WF Fits Stores Lookup Call).
Qed.

Theorem number_find_hit_semantics hashes st rank p fuel name s scratch parent num i j d final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 lookup p name=Some exactNumberFind ->
 invoke p(exec p fuel)name[numberPhysicalTier scratch;encode parent;num;fnvPair(encode parent)num]s=
  Ok([W 1;i;j;d],final) ->
 let value:=makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i in
 let h:=@decode NameKind value in
 final=s /\ U i<nodeCapacity(constructorSchema CNum) /\
 value=encode h /\
 nStoreView st h=Some(NNumber parent(Z.to_nat(U num))) /\
 nStoreDerived st h=nStoreDerOfView hashes st(NNumber parent(Z.to_nat(U num))) /\
 nDenote st h=option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent) /\
 denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount st))value=
  option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent) /\
 exists semanticName,nDenote st h=Some semanticName.
Proof.
 intros WF Fits Stores Lookup Run;cbn zeta.
 destruct(number_find_actual_stores hashes st rank p fuel name s scratch parent num
  [W 1;i;j;d]final WF Fits Stores Lookup Run)as[State Result].
 destruct Result as[[found[slot[distance[Values[Bound Hit]]]]]|[slot[distance[Values Miss]]]].
 - assert(Indices:found=i /\ slot=j /\ distance=d)by(inversion Values;auto).
   destruct Indices as[Found[Slot Distance]];subst found slot distance;subst final.
   pose proof(number_selected_view hashes st rank scratch parent num
    (@decode NameKind(makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i))WF Hit)as View.
   assert(WordFit:U(makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i)<hmodulus).
   { apply schema_handle_fit;[apply constructor_schema_wf|destruct scratch;reflexivity|exact Bound]. }
   assert(Encoded:makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i=
    encode(@decode NameKind(makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i))).
   { symmetry;exact(encode_decode NameKind _ WordFit). }
   pose proof(n_wf_der_exact hashes st rank WF _ _ View)as Derived.
   pose proof(n_denote_unfold st rank _ _(n_wf_rank hashes st rank WF)View)as Denote.
   pose proof(n_denote_memory st(heap s)
    (@decode NameKind(makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i))Fits Stores)as Read.
   rewrite <-Encoded,Denote in Read.
   split;[reflexivity|split;[exact Bound|split;[exact Encoded|split;[exact View|]]]].
   split;[exact Derived|split;[exact Denote|split;[exact Read|]]].
   apply n_denote_live with(rank:=rank);[exact(n_wf_rank hashes st rank WF)|].
   exists(NNumber parent(Z.to_nat(U num)));exact View.
 - pose proof(f_equal(fun xs:list word=>hd(W 0)xs)Values)as Head.
   cbn[hd]in Head;exfalso;apply zero_one_distinct;symmetry;exact Head.
Qed.

End AguaLTypedNameNumberFind.
Print Assumptions AguaLTypedNameNumberFind.number_find_actual.
Print Assumptions AguaLTypedNameNumberFind.number_find_actual_raw.
Print Assumptions AguaLTypedNameNumberFind.number_find_hit_semantics.
