(** Literal pinned nstr_find, nstr_match and limbs_eq entry points.
    These are successful finite L execution statements. They do not assert
    totality, allocating intern_nstr correctness, or native x64 execution.
    The physical pool/FNV hash remains separate from source derived hashes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendStore AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringSlices AguaLArenaNameStores
 AguaLArenaNameMemorySyntax AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameWF
 AguaLArenaTypedNameStringBytes AguaLTypedNameStringProjection AguaLTypedNameStringQuery
 AguaLTypedNameStringFind AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerStringFind.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppendStore AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringSlices AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameWF AguaLArenaTypedNameStringBytes
 AguaLTypedNameStringProjection AguaLTypedNameStringQuery AguaLTypedNameStringFind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem nstr_find st fuel s scratch pre offset length values final :
 NameStores(nStoreGraph st)(heap s) -> U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nstr_find"
  [stringPhysicalTier scratch;pre;offset;length;
   AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes(heap s)offset length)]s=Ok(values,final) ->
 final=s /\ TypedStringFindResult st scratch(@decode NameKind pre)(namePoolBytes(heap s)offset length)values.
Proof.
 intros Stores Pre Run.
 exact(string_find_actual_raw st AguaCheckerSourceProgram fuel "nstr_find" "nstr_match" "limbs_eq"
  s scratch pre offset length values final Stores Pre checker_limbs_eq_lookup checker_nstr_match_lookup
  checker_nstr_find_lookup Run).
Qed.

Theorem nstr_find_query st fuel s scratch parent offset length payload values final :
 NameStores(nStoreGraph st)(heap s) -> StringQuery(heap s)offset length payload ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nstr_find"
  [stringPhysicalTier scratch;encode parent;offset;length;
   AguaLArenaNameStringHash.nameStringHash(encode parent)payload]s=Ok(values,final) ->
 final=s /\ TypedStringFindResult st scratch parent payload values.
Proof.
 intros Stores Query Run.
 exact(string_find_actual_query st AguaCheckerSourceProgram fuel "nstr_find" "nstr_match" "limbs_eq"
  s scratch parent offset length payload values final Stores Query checker_limbs_eq_lookup
  checker_nstr_match_lookup checker_nstr_find_lookup Run).
Qed.

Theorem nstr_find_hit hashes st rank fuel s scratch parent offset length i j d final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nstr_find"
  [stringPhysicalTier scratch;encode parent;offset;length;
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
 intros WF Fits Stores Run.
 exact(string_find_hit_semantics hashes st rank AguaCheckerSourceProgram fuel
  "nstr_find" "nstr_match" "limbs_eq" s scratch parent offset length i j d final
  WF Fits Stores checker_limbs_eq_lookup checker_nstr_match_lookup checker_nstr_find_lookup Run).
Qed.

Theorem nstr_find_hit_source_record hashes st rank fuel s scratch parent offset length i j d final :
 NWFAt hashes st rank -> NameStores(nStoreGraph st)(heap s) ->
 NStoreStringsValid st -> NameStringSlices(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nstr_find"
  [stringPhysicalTier scratch;encode parent;offset;length;
   AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap s)offset length)]s=
  Ok([W 1;i;j;d],final) ->
 final=s /\ SourceStringRecord(heap final)(stringPhysicalTier scratch)i parent
  (namePoolBytes(heap s)offset length).
Proof.
 intros WF Stores Valid Slices Run.
 destruct(string_find_actual st AguaCheckerSourceProgram fuel "nstr_find" "nstr_match" "limbs_eq"
  s scratch parent offset length[W 1;i;j;d]final Stores checker_limbs_eq_lookup
  checker_nstr_match_lookup checker_nstr_find_lookup Run)as[State Result].
 destruct Result as[[found[slot[distance[Values[Bound Hit]]]]]|[slot[distance[Values Miss]]]].
 - assert(Indices:found=i /\ slot=j /\ distance=d)by(inversion Values;auto).
   destruct Indices as[Found[Slot Distance]];subst found slot distance;subst final.
   split;[reflexivity|].
   exact(string_hit_source_record hashes st rank(heap s)scratch parent(namePoolBytes(heap s)offset length)
    i WF Stores Valid Slices Bound Hit).
 - pose proof(f_equal(fun xs:list word=>hd(W 0)xs)Values)as Head.
   cbn[hd]in Head;exfalso;apply zero_one_distinct;symmetry;exact Head.
Qed.

End AguaLTypedNameStringLoaded.
Print Assumptions AguaLTypedNameStringLoaded.nstr_find.
Print Assumptions AguaLTypedNameStringLoaded.nstr_find_query.
Print Assumptions AguaLTypedNameStringLoaded.nstr_find_hit.
Print Assumptions AguaLTypedNameStringLoaded.nstr_find_hit_source_record.
