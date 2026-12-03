(** Source-only consumer of retained actual-call provenance. Reset and pin
    frames establish graph observations at the exact selected state used by
    the record theorem; no arbitrary heap or decoder callback is supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLArenaNameLevelState.
From ConLeche Require Import AguaLArenaNameMemorySyntax.
From ConLeche Require Import AguaLArenaUniverseListPhysical.
From ConLeche Require Import AguaLArenaExprObservation.
From ConLeche Require Import AguaLIwReset.
From ConLeche Require Import AguaCheckerIwReset.
From ConLeche Require Import AguaLIwResetGraph.
From ConLeche Require Import AguaLInstallBranchTrace.
From ConLeche Require Import AguaLInstallSelectedCall.
From ConLeche Require Import AguaLConcreteInstallValueRecords.
From ConLeche Require Import AguaLInstallStepGoTrace.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNameStores AguaLArenaNameLevelState
 AguaLArenaNameMemorySyntax AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLIwReset
 AguaLInstallBranchTrace AguaLInstallSelectedCall AguaLConcreteInstallValueRecords AguaLInstallStepGoTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallResetTrace.
Local Opaque AguaCheckerSourceProgram U W exec invoke add mul.
Definition GraphTracedReturn names levels lists graph fuel index view s values final:=
 exists k reset tag rawName signal last start ciKind vgKind defer,
 let entry:=setLoc(setLoc(setLocs reset[6%nat][])2 tag)3(evalBin BAnd rawName(W 4294967295))in
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))=Ok([],reset)/\
 reset=State(iwResetMemory(heap s))(localsInit[index;view])/\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag/\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName/\
 Branch AguaCheckerSourceProgram k "pin_in" entry start ciKind vgKind defer/\
 heap start=iwResetMemory(heap s)/\
 NameLevelState names levels(heap start)/\UniverseListsObserved lists(heap start)/\ExprObserved graph(heap start)/\
 (forall nf handle,denoteMemorySyntaxName(heap start)nf handle=denoteMemorySyntaxName(heap s)nf handle)/\
 locals start 0%nat=index/\locals start 1%nat=view/\
 SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"
  ciKind vgKind defer start signal last/\
 values=retVal signal/\final=State(heap last)(locals s)/\
 (defer=true->exists newView groupBase,
  values=[newView;W 1;groupBase]/\Records(heap start)(heap final)index ciKind vgKind newView groupBase).
Theorem retained names levels lists graph fuel index view s values final:
 NameLevelState names levels(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 TracedReturn fuel index view s values final->
 GraphTracedReturn names levels lists graph fuel index view s values final.
Proof.
 intros Names Lists Expressions Trace.
 destruct Trace as(k & resetValues & reset & tag & rawName & signal & last & start & ciKind & vgKind & defer &
  Fuel & Reset & Tag & Name & Rows & Pins & BranchRun & StartHeap & Index & View & Selected & Values & Final & Records).
 destruct(checker_iw_reset k(State(heap s)(localsInit[index;view]))resetValues reset Reset)
  as[ResetValues[ResetState Header]].
 subst resetValues.
 assert(Start:heap start=iwResetMemory(heap s)).
 { rewrite StartHeap,ResetState;reflexivity. }
 assert(SelectedNames:NameLevelState names levels(heap start)).
 { rewrite Start;apply AguaLIwResetGraph.name_level;exact Names. }
 assert(SelectedLists:UniverseListsObserved lists(heap start)).
 { rewrite Start;apply AguaLIwResetGraph.universe_graph;exact Lists. }
 assert(SelectedExpressions:ExprObserved graph(heap start)).
 { rewrite Start;apply AguaLIwResetGraph.expression_graph;exact Expressions. }
 assert(NamesRead:forall nf handle,
  denoteMemorySyntaxName(heap start)nf handle=denoteMemorySyntaxName(heap s)nf handle).
 { intros;rewrite Start;apply(AguaLIwResetGraph.name_decoder names).
   exact(state_names _ _ _ Names). }
 exists k,reset,tag,rawName,signal,last,start,ciKind,vgKind,defer.
 exact(conj Fuel(conj Reset(conj ResetState(conj Tag(conj Name(conj BranchRun(conj Start
  (conj SelectedNames(conj SelectedLists(conj SelectedExpressions(conj NamesRead(conj Index
   (conj View(conj Selected(conj Values(conj Final Records)))))))))))))))).
Qed.
End AguaLInstallResetTrace.
Print Assumptions AguaLInstallResetTrace.retained.
