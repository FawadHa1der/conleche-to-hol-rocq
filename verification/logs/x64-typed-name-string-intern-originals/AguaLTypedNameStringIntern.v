(** Source-only full concrete result for successful actual intern_nstr.
    Persistent and scratch hits/misses are derived from execution, including
    actual pool hashing and the complete checked push/growth path. Full
    source NWFAt and physical NameStores, exact UTF8 validity and RSlice,
    canonical typed/heap denotation and the exact AM state update follow.

    Query validity/liveness and the flag-zero offset condition are genuine
    incoming obligations. This does not discharge parser callers, promotion
    or reset, global reachability, totality, native String/hash realization,
    the compiler/ABI/ISA endpoint, or full enclosing L/Ls/E/Core WF. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax StringStorage X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLCoreGrowth AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
 AguaLArenaStringInternCode AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameStringBytes AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameStringQuery AguaLTypedNameStringInternModel AguaLTypedNameStringInternActual.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLCoreGrowth AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaNameMemorySyntax
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode
 AguaLArenaStringInternCode AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameStringBytes AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameStringQuery AguaLTypedNameStringInternModel AguaLTypedNameStringInternActual.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringIntern.

Record ConcreteStringIntern hashes st rank parent payload state values final h ns : Prop := MakeConcreteStringIntern {
 nstr_returned:values=[encode h];
 nstr_locals:locals final=locals state;
 nstr_intern:nStoreIntern hashes st(NString parent payload)=(ns,h);
 nstr_checked:nStoreInternChecked hashes st(NString parent payload)=Some(h,ns);
 nstr_wf:NWFAt hashes ns(nInternRank st rank(NString parent payload));
 nstr_numbers:NStoreNumbersFit ns;
 nstr_strings:NStoreStringsValid ns;
 nstr_stores:NameStores(nStoreGraph ns)(heap final);
 nstr_slices:NameStringSlices(heap final);
 nstr_view:nStoreView ns h=Some(NString parent payload);
 nstr_derived:nStoreDerived ns h=nStoreDerOfView hashes st(NString parent payload);
 nstr_denotation:nDenote ns h=option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 nstr_heap:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
  option_map(fun q=>Syntax.NStr q payload)(nDenote st parent);
 nstr_semantics:exists parentName,nDenote st parent=Some parentName /\
  nDenote ns h=Some(Syntax.NStr parentName payload) /\
  denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
   Some(Syntax.NStr parentName payload) /\ SourceNameStringsValid(Syntax.NStr parentName payload);
 nstr_old_views:forall i v,nStoreView st i=Some v -> nStoreView ns i=Some v;
 nstr_old_denotation:forall i,NLive st i -> nDenote ns i=nDenote st i;
 nstr_scratch:nScratchOn ns=nScratchOn st;
 nstr_frame:ConstructorFrame CStr(heap state)(heap final)
}.

Theorem string_intern_full hashes st rank parent payload p fuel name hashName findName matchName eqName pushName
 pb sb state offset length values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st(NString parent payload) -> NameStores(nStoreGraph st)(heap state) ->
 NameStringSlices(heap state) -> StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) -> WordBases(constructorSchema CStr)pb sb ->
 lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
 lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 lookup p name=Some(exactStringIntern hashName findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes st rank parent payload state values final h ns.
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Bases Hash Eq Match Find Push Lookup Run.
 destruct(string_actual_typed hashes st parent payload p fuel name hashName findName matchName eqName pushName
  pb sb state offset length values final Stores Slices Query Offset Bases Hash Eq Match Find Push Lookup Run)
  as[h[ns[Values[Locals[Intern[Checked[Post[AfterSlices Frame]]]]]]]].
 destruct(n_checked_spec hashes st rank(NString parent payload)h ns WF Valid Checked)
  as[After[View[Derived[Denote[Total[Views[Old Mode]]]]]]].
 pose proof(string_checked_numbers_fit hashes st parent payload h ns Fits Checked)as FitsAfter.
 pose proof(n_checked_strings_valid hashes st(NString parent payload)h ns Strings(proj1(proj2 Query))Checked)
  as StringsAfter.
 pose proof(n_denote_memory ns(heap final)h FitsAfter Post)as Read;rewrite Denote in Read.
 assert(ParentLive:NLive st parent).
 { apply(Valid parent);left;reflexivity. }
 destruct(n_denote_live st rank parent(n_wf_rank hashes st rank WF)ParentLive)as[parentName Parent].
 assert(Meaning:nDenote ns h=Some(Syntax.NStr parentName payload)).
 { rewrite Denote;change(option_map(fun q=>Syntax.NStr q payload)(nDenote st parent)=
    Some(Syntax.NStr parentName payload));rewrite Parent;reflexivity. }
 assert(Memory:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
   Some(Syntax.NStr parentName payload)).
 { rewrite Read;change(option_map(fun q=>Syntax.NStr q payload)(nDenote st parent)=
    Some(Syntax.NStr parentName payload));rewrite Parent;reflexivity. }
 pose proof(n_denote_strings_valid ns h(Syntax.NStr parentName payload)StringsAfter Meaning)as Source.
 exists h,ns;constructor;try assumption.
 exists parentName;split;[exact Parent|split;[exact Meaning|split;assumption]].
Qed.

Theorem string_intern_am hashes a rank parent payload p fuel name hashName findName matchName eqName pushName
 pb sb state offset length values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NStoreStringsValid(eNames(arenaStore a)) -> NViewOK(eNames(arenaStore a))(NString parent payload) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) -> WordBases(constructorSchema CStr)pb sb ->
 lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
 lookup p matchName=Some(exactNameStringMatch eqName) ->
 lookup p findName=Some(exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
 lookup p name=Some(exactStringIntern hashName findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes(eNames(arenaStore a))rank parent payload state values final h ns /\
 internNNode hashes(NString parent payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Bases Hash Eq Match Find Push Lookup Run.
 destruct(string_intern_full hashes(eNames(arenaStore a))rank parent payload p fuel name hashName
  findName matchName eqName pushName pb sb state offset length values final
  WF Fits Strings Valid Stores Slices Query Offset Bases Hash Eq Match Find Push Lookup Run)as[h[ns Result]].
 exists h,ns;split;[exact Result|].
 rewrite intern_n_node_checked,(nstr_checked hashes(eNames(arenaStore a))rank parent payload state values final h ns Result).
 reflexivity.
Qed.

End AguaLTypedNameStringIntern.
Print Assumptions AguaLTypedNameStringIntern.string_intern_full.
Print Assumptions AguaLTypedNameStringIntern.string_intern_am.
