(** Source-only allocating miss bridge for actual nstr_push. The raw call
    returns the old count; the separate handle equation identifies the word
    assembled by intern_nstr. Full NWFAt, exact post NameStores, UTF-8 and
    RSlice overlays, and canonical heap readback follow from actual success.

    The global find miss is the genuine incoming allocating-branch fact.
    It is to be derived from the persistent/scratch find calls when the
    enclosing four-branch intern_nstr theorem is composed. No poststore,
    capacity, successful readback, or physical/source hash equality is an
    endpoint premise. This is not yet that enclosing theorem or totality. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax StringStorage X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaNameStringSlices
 AguaLArenaNameMemorySyntax AguaLArenaStringFreshDenotation AguaLArenaStringPushCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameStringBytes AguaLTypedNameStringQuery AguaLTypedNameStringInternModel
 AguaLTypedNameStringInternPush AguaLTypedNameStringInternSlices.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaNameStringSlices
 AguaLArenaNameMemorySyntax AguaLArenaStringFreshDenotation AguaLArenaStringPushCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameStringBytes AguaLTypedNameStringQuery AguaLTypedNameStringInternModel
 AguaLTypedNameStringInternPush AguaLTypedNameStringInternSlices.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternPushWF.
Local Opaque U W.

Theorem string_selected_record_slice st m offset length :
 NameStores(nStoreGraph st)m -> PoolSliceLive m offset length ->
 (scratchFlag m=W 0 -> U offset<1099511627776) ->
 RecordSliceLive m(nameTierWord(nScratchOn st))offset length.
Proof.
 intros Stores Slice Offset;apply record_slice_intern;[exact Slice|exact Offset|].
 intro Selected;pose proof(proj1(proj1 Stores))as Mode.
 change(negb(eqb(scratchFlag m)(W 0))=nScratchOn st)in Mode.
 destruct(nScratchOn st)eqn:On;[discriminate|].
 destruct(eqb(scratchFlag m)(W 0))eqn:Flag;[apply eqb_spec;exact Flag|discriminate].
Qed.

Record ConcreteStringPush hashes st rank parent payload state values final h ns : Prop :=
 MakeConcreteStringPush {
 string_push_store:ns=nStoreAppend hashes st(NString parent payload);
 string_push_handle:h=nStoreFresh st(NString parent payload);
 string_push_return:values=[count(constructorSchema CStr)(heap state)(nameTierWord(nScratchOn st))];
 string_push_locals:locals final=locals state;
 string_push_word:makeHandle(constructorSchema CStr)(nameTierWord(nScratchOn st))
  (count(constructorSchema CStr)(heap state)(nameTierWord(nScratchOn st)))=encode h;
 string_push_intern:nStoreIntern hashes st(NString parent payload)=(ns,h);
 string_push_checked:nStoreInternChecked hashes st(NString parent payload)=Some(h,ns);
 string_push_wf:NWFAt hashes ns(nInternRank st rank(NString parent payload));
 string_push_numbers:NStoreNumbersFit ns;
 string_push_strings:NStoreStringsValid ns;
 string_push_stores:NameStores(nStoreGraph ns)(heap final);
 string_push_slices:NameStringSlices(heap final);
 string_push_record:SourceStringRecord(heap final)(nameTierWord(nScratchOn st))
  (count(constructorSchema CStr)(heap state)(nameTierWord(nScratchOn st)))parent payload;
 string_push_view:nStoreView ns h=Some(NString parent payload);
 string_push_derived:nStoreDerived ns h=nStoreDerOfView hashes st(NString parent payload);
 string_push_denotation:nDenote ns h=option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 string_push_heap:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
  option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 string_push_semantics:exists parentName,nDenote st parent=Some parentName /\
  nDenote ns h=Some(Syntax.NStr parentName payload) /\
  denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
   Some(Syntax.NStr parentName payload) /\ SourceNameStringsValid(Syntax.NStr parentName payload);
 string_push_old_views:forall i v,nStoreView st i=Some v -> nStoreView ns i=Some v;
 string_push_old_denotation:forall i,NLive st i -> nDenote ns i=nDenote st i;
 string_push_scratch:nScratchOn ns=nScratchOn st;
 string_push_frame:ConstructorFrame CStr(heap state)(heap final)
}.

Theorem string_push_full hashes st rank parent payload p name fuel state offset length j d values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st(NString parent payload) -> NameStores(nStoreGraph st)(heap state) ->
 NameStringSlices(heap state) -> StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) ->
 nStoreFind st(NString parent payload)=None ->
 nameStringProbe(heap state)(nameTierWord(nScratchOn st))(encode parent)offset length=[W 0;W 0;j;d] ->
 lookup p name=Some completeStringPush ->
 invoke p(exec p fuel)name[nameTierWord(nScratchOn st);encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)payload;j]state=Ok(values,final) ->
 exists h ns,ConcreteStringPush hashes st rank parent payload state values final h ns.
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Miss Probe Lookup Run.
 pose proof(string_query_bytes(heap state)offset length payload Query)as Bytes.
 assert(Hash:AguaLArenaNameStringHash.nameStringHash(encode parent)payload=
  AguaLArenaNameStringHash.nameStringHash(encode parent)(namePoolBytes(heap state)offset length))
  by(rewrite Bytes;reflexivity).
 destruct(string_call_stores(nStoreGraph st)p name fuel state(nScratchOn st)(encode parent)
  offset length(AguaLArenaNameStringHash.nameStringHash(encode parent)payload)j d values final
  (nStoreDerOfView hashes st(NString parent payload))Stores eq_refl Hash Probe Lookup Run)
  as[Values[Locals[Post Frame]]].
 rewrite Bytes in Post.
 pose proof(string_after_typed_capacity st(heap state)(heap final)parent payload _ Post)as Cap.
 pose proof(string_after_typed_projection hashes st(heap state)parent payload Stores Cap)as Projection.
 rewrite Projection in Post.
 assert(Checked:nStoreInternChecked hashes st(NString parent payload)=
  Some(nStoreFresh st(NString parent payload),nStoreAppend hashes st(NString parent payload))).
 { exact(n_checked_miss hashes st(NString parent payload)Miss Cap). }
 assert(Intern:nStoreIntern hashes st(NString parent payload)=
  (nStoreAppend hashes st(NString parent payload),nStoreFresh st(NString parent payload))).
 { rewrite n_intern_find_equation,Miss;reflexivity. }
 destruct(n_checked_spec hashes st rank(NString parent payload)
  (nStoreFresh st(NString parent payload))(nStoreAppend hashes st(NString parent payload))
  WF Valid Checked)as[After[View[Derived[Denote[Total[Views[Old Mode]]]]]]].
 pose proof(string_append_numbers_fit hashes st parent payload Fits)as FitsAfter.
 assert(StringsAfter:NStoreStringsValid(nStoreAppend hashes st(NString parent payload))).
 { apply n_append_strings_valid;[exact Strings|exact(proj1(proj2 Query))]. }
 assert(Tier:U(nameTierWord(nScratchOn st))<2)by(destruct(nScratchOn st);reflexivity).
 pose proof(string_selected_record_slice st(heap state)offset length Stores(proj1 Query)Offset)as Slice.
 destruct(string_call_slices(nStoreGraph st)p name fuel state(nameTierWord(nScratchOn st))
  parent offset length payload j d values final Stores Tier Query Slice Slices Probe Lookup Run)
  as[SlicesAfter RecordAfter].
 pose proof(string_selected_fresh_word st(heap state)parent payload Stores Cap)as Word.
 pose proof(n_denote_memory(nStoreAppend hashes st(NString parent payload))(heap final)
  (nStoreFresh st(NString parent payload))FitsAfter Post)as Read.
 rewrite Denote in Read.
 assert(ParentLive:NLive st parent).
 { apply(Valid parent);left;reflexivity. }
 destruct(n_denote_live st rank parent(n_wf_rank hashes st rank WF)ParentLive)as[parentName Parent].
 assert(Meaning:nDenote(nStoreAppend hashes st(NString parent payload))
  (nStoreFresh st(NString parent payload))=Some(Syntax.NStr parentName payload)).
 { rewrite Denote;change(option_map(fun q=>Syntax.NStr q payload)(nDenote st parent)=
    Some(Syntax.NStr parentName payload));rewrite Parent;reflexivity. }
 assert(Memory:denoteMemorySyntaxName(heap final)
  (Datatypes.S(nNodeCount(nStoreAppend hashes st(NString parent payload))))
  (encode(nStoreFresh st(NString parent payload)))=Some(Syntax.NStr parentName payload)).
 { rewrite Read;change(option_map(fun q=>Syntax.NStr q payload)(nDenote st parent)=
    Some(Syntax.NStr parentName payload));rewrite Parent;reflexivity. }
 pose proof(n_denote_strings_valid(nStoreAppend hashes st(NString parent payload))
  (nStoreFresh st(NString parent payload))(Syntax.NStr parentName payload)StringsAfter Meaning)as Source.
 exists(nStoreFresh st(NString parent payload)),(nStoreAppend hashes st(NString parent payload)).
 constructor;try reflexivity;try assumption.
 exists parentName;split;[exact Parent|split;[exact Meaning|split;assumption]].
Qed.

End AguaLTypedNameStringInternPushWF.
Print Assumptions AguaLTypedNameStringInternPushWF.string_selected_record_slice.
Print Assumptions AguaLTypedNameStringInternPushWF.string_push_full.
