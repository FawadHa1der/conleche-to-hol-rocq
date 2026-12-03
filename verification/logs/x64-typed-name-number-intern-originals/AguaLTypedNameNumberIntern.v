(** Full concrete name-number result from actual successful interning:
    exact typed checked result, all twelve NWFAt clauses, real post-memory
    NameStores, complete derived metadata, and canonical heap-only name
    semantics. Input meaning is derived from structural child liveness.

    This is partial correctness of the exact L call, not totality, native
    execution, full enclosing Ls/E/Core WF, String validity, or realization
    of the explicit abstract hash primitives. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaWordInternModel
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys
 AguaLArenaTypedNameNumberProjection AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameNumberInternModel AguaLTypedNameNumberInternActual.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaWordInternModel
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys
 AguaLArenaTypedNameNumberProjection AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameNumberInternModel AguaLTypedNameNumberInternActual.
Unset Implicit Arguments.
Module AguaLTypedNameNumberIntern.

Record ConcreteNumberIntern hashes st rank parent num s values final h ns : Prop := MakeConcreteNumberIntern {
 nnum_returned:values=[encode h];
 nnum_locals:locals final=locals s;
 nnum_intern:nStoreIntern hashes st(numberQuery parent num)=(ns,h);
 nnum_checked:nStoreInternChecked hashes st(numberQuery parent num)=Some(h,ns);
 nnum_wf:NWFAt hashes ns(nInternRank st rank(numberQuery parent num));
 nnum_numbers:NStoreNumbersFit ns;
 nnum_stores:NameStores(nStoreGraph ns)(heap final);
 nnum_view:nStoreView ns h=Some(numberQuery parent num);
 nnum_derived:nStoreDerived ns h=nStoreDerOfView hashes st(numberQuery parent num);
 nnum_denotation:nDenote ns h=option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent);
 nnum_heap:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
  option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent);
 nnum_semantics:exists parentName,nDenote st parent=Some parentName /\
  nDenote ns h=Some(Syntax.NNum parentName(Z.to_nat(U num))) /\
  denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount ns))(encode h)=
   Some(Syntax.NNum parentName(Z.to_nat(U num)));
 nnum_old_views:forall i v,nStoreView st i=Some v -> nStoreView ns i=Some v;
 nnum_old_denotation:forall i,NLive st i -> nDenote ns i=nDenote st i;
 nnum_scratch:nScratchOn ns=nScratchOn st;
 nnum_frame:ConstructorFrame CNum(heap s)(heap final)
}.

Theorem number_intern_full hashes st rank parent num p fuel name findName pushName pb sb s values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NViewOK st(numberQuery parent num) ->
 NameStores(nStoreGraph st)(heap s) -> WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 lookup p name=Some(exactNumberIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;num]s=Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes st rank parent num s values final h ns.
Proof.
 intros WF Fits Valid Stores Bases Find Push Lookup Run.
 destruct(number_actual_typed hashes st rank parent num p fuel name findName pushName pb sb s values final
  WF Fits Stores Bases Find Push Lookup Run)as[h[ns[Values[Locals[Intern[Checked[Post Frame]]]]]]].
 destruct(n_checked_spec hashes st rank(numberQuery parent num)h ns WF Valid Checked)
  as[After[View[Derived[Denote[Total[Views[Old Mode]]]]]]].
 pose proof(number_checked_fit hashes st parent(Z.to_nat(U num))h ns Fits(word_number_fits num)Checked)as FitsAfter.
 pose proof(n_denote_memory ns(heap final)h FitsAfter Post)as Read.
 rewrite Denote in Read.
 assert(ParentLive:NLive st parent).
 { apply(Valid parent);left;reflexivity. }
 destruct(n_denote_live st rank parent(n_wf_rank hashes st rank WF)ParentLive)as[parentName Parent].
 exists h,ns;constructor;try assumption.
 exists parentName;split;[exact Parent|split].
 - rewrite Denote;change(option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent)=
    Some(Syntax.NNum parentName(Z.to_nat(U num))));rewrite Parent;reflexivity.
 - rewrite Read;change(option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent)=
    Some(Syntax.NNum parentName(Z.to_nat(U num))));rewrite Parent;reflexivity.
Qed.

Theorem number_intern_am hashes a rank parent num p fuel name findName pushName pb sb s values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NViewOK(eNames(arenaStore a))(numberQuery parent num) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap s) -> WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 lookup p name=Some(exactNumberIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;num]s=Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes(eNames(arenaStore a))rank parent num s values final h ns /\
 internNNode hashes(numberQuery parent num)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Valid Stores Bases Find Push Lookup Run.
 destruct(number_intern_full hashes(eNames(arenaStore a))rank parent num p fuel name findName pushName pb sb
  s values final WF Fits Valid Stores Bases Find Push Lookup Run)as[h[ns Result]].
 exists h,ns;split;[exact Result|].
 rewrite intern_n_node_checked,
  (nnum_checked hashes(eNames(arenaStore a))rank parent num s values final h ns Result);reflexivity.
Qed.

End AguaLTypedNameNumberIntern.
Print Assumptions AguaLTypedNameNumberIntern.number_intern_full.
Print Assumptions AguaLTypedNameNumberIntern.number_intern_am.
