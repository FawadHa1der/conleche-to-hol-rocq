(** Exact lifting through pinned Store.lean:1459-1486 and the checked
    Monad.lean:378-401 viewN / internNNode entry points. Every enclosing
    record field is real data. Temporary empty assignments are removed
    only by their definitional record-update equations.

    The theorem here establishes the complete nested NStore invariant;
    it does not claim full LStoreWF, StoreWF, CoreS, native hash realization
    or physical-memory refinement for the enclosing state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLsStore AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameOperations
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameInternWF AguaLArenaTypedNameIntern.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLsStore AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNameOperations
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameInternWF AguaLArenaTypedNameIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameInternState.

Definition eNames (st:EStore) : NStore := lNames(lsLevels(eLists st)).
Definition withLNames (st:LStore) (ns:NStore) : LStore :=
 MakeLStore ns(lPers st)(lScr st)(lScratchOn st).
Definition withLsLevels (st:LsStore) (ls:LStore) : LsStore :=
 MakeLsStore ls(lsPers st)(lsScr st)(lsScratchOn st).
Definition withENames (st:EStore) (ns:NStore) : EStore :=
 withELists st(withLsLevels(eLists st)(withLNames(lsLevels(eLists st))ns)).
Definition withArenaNames (a:AState) (ns:NStore) : AState :=
 withArenaStore a(withENames(arenaStore a)ns).

Definition lStoreInternName (hashes:NameHashPrimitives) (st:LStore) (v:NNodeView)
 : LStore*handle NameKind :=
 let '(ns,h):=nStoreIntern hashes(lNames st)v in(withLNames st ns,h).
Definition lsStoreInternName (hashes:NameHashPrimitives) (st:LsStore) (v:NNodeView)
 : LsStore*handle NameKind :=
 let '(ls,h):=lStoreInternName hashes(lsLevels st)v in(withLsLevels st ls,h).
Definition eStoreInternName (hashes:NameHashPrimitives) (st:EStore) (v:NNodeView)
 : EStore*handle NameKind :=
 let '(lss,h):=lsStoreInternName hashes(eLists st)v in(withELists st lss,h).

Theorem e_intern_name_flat hashes st v : eStoreInternName hashes st v=
 let '(ns,h):=nStoreIntern hashes(eNames st)v in(withENames st ns,h).
Proof.
 unfold eStoreInternName,lsStoreInternName,lStoreInternName,eNames.
 destruct(nStoreIntern hashes(lNames(lsLevels(eLists st)))v);reflexivity.
Qed.
Theorem with_e_names_self st : withENames st(eNames st)=st.
Proof. destruct st as[[[ns lp ls lon]lsp lss lson]ep es eon];reflexivity. Qed.
Theorem with_arena_names_self a : withArenaNames a(eNames(arenaStore a))=a.
Proof.
 unfold withArenaNames;rewrite with_e_names_self;destruct a;reflexivity.
Qed.
Theorem with_e_names_read st ns : eNames(withENames st ns)=ns.
Proof. reflexivity. Qed.

Definition viewN (h:handle NameKind) : AM NNodeView := fun a=>
 match nStoreView(eNames(arenaStore a))h with
 | Some v=>ArenaOK(v,a)
 | None=>ArenaError(Internal "arena: dangling name handle")
 end.
Definition internNNode (hashes:NameHashPrimitives) (v:NNodeView) : AM(handle NameKind) := fun a=>
 let ns:=eNames(arenaStore a)in
 match nStoreFind ns v with
 | Some h=>ArenaOK(h,a)
 | None=>let n:=if nScratchOn ns then nTableSizeOf(nScr ns)v else nTableSizeOf(nPers ns)v in
   if Z.of_nat n<?nameIndexCap then
    let '(store,h):=eStoreInternName hashes(arenaStore a)v in
    ArenaOK(h,withArenaStore a store)
   else ArenaError(Native "arena: name constructor array full")
 end.

Theorem intern_n_node_checked hashes v a : internNNode hashes v a=
 match nStoreInternChecked hashes(eNames(arenaStore a))v with
 | Some(h,ns)=>ArenaOK(h,withArenaNames a ns)
 | None=>ArenaError(Native "arena: name constructor array full")
 end.
Proof.
 unfold internNNode,nStoreInternChecked.
 destruct(nStoreFind(eNames(arenaStore a))v)as[h|];[rewrite with_arena_names_self;reflexivity|].
 unfold nSelected;destruct(nScratchOn(eNames(arenaStore a)));cbn beta iota zeta;
 [destruct(Z.of_nat(nTableSizeOf(nScr(eNames(arenaStore a)))v)<?nameIndexCap)
 |destruct(Z.of_nat(nTableSizeOf(nPers(eNames(arenaStore a)))v)<?nameIndexCap)];
 try reflexivity;rewrite e_intern_name_flat;
 destruct(nStoreIntern hashes(eNames(arenaStore a))v);reflexivity.
Qed.
Theorem intern_n_node_hit hashes v a h : nStoreFind(eNames(arenaStore a))v=Some h ->
 internNNode hashes v a=ArenaOK(h,a).
Proof. intro Hit;unfold internNNode;rewrite Hit;reflexivity. Qed.
Theorem intern_n_node_failure hashes v a :
 internNNode hashes v a=ArenaError(Native "arena: name constructor array full") <->
 nStoreFind(eNames(arenaStore a))v=None /\
 nameIndexCap<=Z.of_nat(nTableSizeOf(nSelected(eNames(arenaStore a)))v).
Proof.
 rewrite <- (n_checked_failure_iff hashes(eNames(arenaStore a))v),intern_n_node_checked.
 destruct(nStoreInternChecked hashes(eNames(arenaStore a))v)as[[h ns]|];
 split;intro Run;try discriminate;reflexivity.
Qed.

Theorem intern_n_node_fields hashes v a h a' : internNNode hashes v a=ArenaOK(h,a') ->
 arenaMemos a'=arenaMemos a /\ arenaCaches a'=arenaCaches a /\ arenaPins a'=arenaPins a /\
 ePers(arenaStore a')=ePers(arenaStore a) /\ eScr(arenaStore a')=eScr(arenaStore a) /\
 eScratchOn(arenaStore a')=eScratchOn(arenaStore a) /\
 lsPers(eLists(arenaStore a'))=lsPers(eLists(arenaStore a)) /\
 lsScr(eLists(arenaStore a'))=lsScr(eLists(arenaStore a)) /\
 lsScratchOn(eLists(arenaStore a'))=lsScratchOn(eLists(arenaStore a)) /\
 lPers(lsLevels(eLists(arenaStore a')))=lPers(lsLevels(eLists(arenaStore a))) /\
 lScr(lsLevels(eLists(arenaStore a')))=lScr(lsLevels(eLists(arenaStore a))) /\
 lScratchOn(lsLevels(eLists(arenaStore a')))=lScratchOn(lsLevels(eLists(arenaStore a))) /\
 nScratchOn(eNames(arenaStore a'))=nScratchOn(eNames(arenaStore a)).
Proof.
 rewrite intern_n_node_checked.
 destruct(nStoreInternChecked hashes(eNames(arenaStore a))v)as[[found ns]|]eqn:Checked;[|discriminate].
 intro Run;injection Run as Same State;subst found a'.
 destruct(n_checked_result hashes(eNames(arenaStore a))v h ns Checked)as[Intern Cap].
 pose proof(n_intern_flag hashes(eNames(arenaStore a))v)as Flag.
 rewrite Intern in Flag;cbn[fst]in Flag.
 repeat split;try reflexivity;exact Flag.
Qed.

Theorem intern_n_node_spec hashes v a rank h a' :
 NWFAt hashes(eNames(arenaStore a))rank -> NViewOK(eNames(arenaStore a))v ->
 internNNode hashes v a=ArenaOK(h,a') ->
 NWFAt hashes(eNames(arenaStore a'))(nInternRank(eNames(arenaStore a))rank v) /\
 nStoreView(eNames(arenaStore a'))h=Some v /\
 nStoreDerived(eNames(arenaStore a'))h=nStoreDerOfView hashes(eNames(arenaStore a))v /\
 nDenote(eNames(arenaStore a'))h=nDenoteView(eNames(arenaStore a))v /\
 (exists name,nDenote(eNames(arenaStore a'))h=Some name) /\
 (forall i u,nStoreView(eNames(arenaStore a))i=Some u -> nStoreView(eNames(arenaStore a'))i=Some u) /\
 (forall i,NLive(eNames(arenaStore a))i -> nDenote(eNames(arenaStore a'))i=nDenote(eNames(arenaStore a))i) /\
 nScratchOn(eNames(arenaStore a'))=nScratchOn(eNames(arenaStore a)).
Proof.
 intros WF Valid;rewrite intern_n_node_checked.
 destruct(nStoreInternChecked hashes(eNames(arenaStore a))v)as[[found ns]|]eqn:Checked;[|discriminate].
 intro Run;injection Run as Same State;subst found a'.
 exact(n_checked_spec hashes(eNames(arenaStore a))rank v h ns WF Valid Checked).
Qed.

End AguaLArenaTypedNameInternState.
Print Assumptions AguaLArenaTypedNameInternState.intern_n_node_checked.
Print Assumptions AguaLArenaTypedNameInternState.intern_n_node_failure.
Print Assumptions AguaLArenaTypedNameInternState.intern_n_node_fields.
Print Assumptions AguaLArenaTypedNameInternState.intern_n_node_spec.
