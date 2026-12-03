(** Exact LsStore/EStore.internLevel lifting (Store.lean:1473-1494) and
    Monad.lean:437-460 viewL/internLNode. The source probes before checking
    capacity and preserves the actual complete enclosing records on hits.
    Misses update only the nested LStore, retaining the complete NStore.

    The theorem establishes full LWFAt and canonical returned meaning.
    It is not full LsStoreWF/StoreWF/CoreS or native execution. Recursive
    syntax-tree internLevel, name-tree interning and promotion are separate
    source operations, not replaced here by an assumed-correct callback. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLsStore AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternState
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLsStore AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternState
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelInternState.

Definition eLevels (st:EStore) : LStore := lsLevels(eLists st).
Definition withELevels (st:EStore) (levels:LStore) : EStore :=
 withELists st(withLsLevels(eLists st)levels).
Definition withArenaLevels (a:AState) (levels:LStore) : AState :=
 withArenaStore a(withELevels(arenaStore a)levels).
Definition lsStoreInternLevel (hashes:NameHashPrimitives) (st:LsStore) (v:LNodeView)
 : LsStore*handle LevelKind :=
 let '(levels,h):=lStoreIntern hashes(lsLevels st)v in(withLsLevels st levels,h).
Definition eStoreInternLevel (hashes:NameHashPrimitives) (st:EStore) (v:LNodeView)
 : EStore*handle LevelKind :=
 let '(lists,h):=lsStoreInternLevel hashes(eLists st)v in(withELists st lists,h).

Theorem e_intern_level_flat hashes st v : eStoreInternLevel hashes st v=
 let '(levels,h):=lStoreIntern hashes(eLevels st)v in(withELevels st levels,h).
Proof.
 unfold eStoreInternLevel,lsStoreInternLevel,eLevels.
 destruct(lStoreIntern hashes(lsLevels(eLists st))v);reflexivity.
Qed.
Theorem with_e_levels_self st : withELevels st(eLevels st)=st.
Proof. destruct st as[[levels p s on]ep es eon];reflexivity. Qed.
Theorem with_arena_levels_self a : withArenaLevels a(eLevels(arenaStore a))=a.
Proof. unfold withArenaLevels;rewrite with_e_levels_self;destruct a;reflexivity. Qed.
Theorem with_e_levels_read st levels : eLevels(withELevels st levels)=levels.
Proof. reflexivity. Qed.

Definition viewL (h:handle LevelKind) : AM LNodeView := fun a=>
 match lStoreView(eLevels(arenaStore a))h with
 |Some v=>ArenaOK(v,a)
 |None=>ArenaError(Internal "arena: dangling level handle") end.
Definition internLNode (hashes:NameHashPrimitives) (v:LNodeView) : AM(handle LevelKind) := fun a=>
 let levels:=eLevels(arenaStore a)in
 match lStoreFind levels v with
 |Some h=>ArenaOK(h,a)
 |None=>let n:=if lScratchOn levels then lTableSizeOf(lScr levels)v else lTableSizeOf(lPers levels)v in
   if Z.of_nat n<?levelIndexCap then
    let '(store,h):=eStoreInternLevel hashes(arenaStore a)v in ArenaOK(h,withArenaStore a store)
   else ArenaError(Native "arena: level constructor array full") end.

Theorem intern_l_node_checked hashes v a : internLNode hashes v a=
 match lStoreInternChecked hashes(eLevels(arenaStore a))v with
 |Some(h,levels)=>ArenaOK(h,withArenaLevels a levels)
 |None=>ArenaError(Native "arena: level constructor array full") end.
Proof.
 unfold internLNode,lStoreInternChecked.
 destruct(lStoreFind(eLevels(arenaStore a))v)as[h|];[rewrite with_arena_levels_self;reflexivity|].
 unfold lSelected;destruct(lScratchOn(eLevels(arenaStore a)));cbn beta iota zeta;
 [destruct(Z.of_nat(lTableSizeOf(lScr(eLevels(arenaStore a)))v)<?levelIndexCap)
 |destruct(Z.of_nat(lTableSizeOf(lPers(eLevels(arenaStore a)))v)<?levelIndexCap)];
 try reflexivity;rewrite e_intern_level_flat;
 destruct(lStoreIntern hashes(eLevels(arenaStore a))v);reflexivity.
Qed.
Theorem intern_l_node_hit hashes v a h : lStoreFind(eLevels(arenaStore a))v=Some h ->
 internLNode hashes v a=ArenaOK(h,a).
Proof. intro Hit;unfold internLNode;rewrite Hit;reflexivity. Qed.
Theorem intern_l_node_failure hashes v a :
 internLNode hashes v a=ArenaError(Native "arena: level constructor array full") <->
 lStoreFind(eLevels(arenaStore a))v=None /\
 levelIndexCap<=Z.of_nat(lTableSizeOf(lSelected(eLevels(arenaStore a)))v).
Proof.
 rewrite <-(l_checked_failure_iff hashes(eLevels(arenaStore a))v),intern_l_node_checked.
 destruct(lStoreInternChecked hashes(eLevels(arenaStore a))v)as[[h levels]|];
 split;intro Run;try discriminate;reflexivity.
Qed.
Theorem intern_l_node_fields hashes v a h a' : internLNode hashes v a=ArenaOK(h,a') ->
 arenaMemos a'=arenaMemos a /\ arenaCaches a'=arenaCaches a /\ arenaPins a'=arenaPins a /\
 ePers(arenaStore a')=ePers(arenaStore a) /\ eScr(arenaStore a')=eScr(arenaStore a) /\
 eScratchOn(arenaStore a')=eScratchOn(arenaStore a) /\
 lsPers(eLists(arenaStore a'))=lsPers(eLists(arenaStore a)) /\
 lsScr(eLists(arenaStore a'))=lsScr(eLists(arenaStore a)) /\
 lsScratchOn(eLists(arenaStore a'))=lsScratchOn(eLists(arenaStore a)) /\
 lNames(eLevels(arenaStore a'))=lNames(eLevels(arenaStore a)) /\
 lScratchOn(eLevels(arenaStore a'))=lScratchOn(eLevels(arenaStore a)).
Proof.
 rewrite intern_l_node_checked.
 destruct(lStoreInternChecked hashes(eLevels(arenaStore a))v)as[[found levels]|]eqn:Checked;[|discriminate].
 intro Run;injection Run as Same State;subst found a'.
 destruct(l_checked_result hashes(eLevels(arenaStore a))v h levels Checked)as[Intern Cap].
 pose proof(l_intern_flag hashes(eLevels(arenaStore a))v)as Flag.
 pose proof(l_intern_names hashes(eLevels(arenaStore a))v)as Names.
 rewrite Intern in Flag,Names;cbn[fst]in Flag,Names.
 repeat split;try reflexivity;assumption.
Qed.
Theorem intern_l_node_spec hashes v a rank h a' :
 LWFAt hashes(eLevels(arenaStore a))rank -> LViewOK(eLevels(arenaStore a))v ->
 internLNode hashes v a=ArenaOK(h,a') ->
 LWFAt hashes(eLevels(arenaStore a'))(lInternRank(eLevels(arenaStore a))rank v) /\
 lStoreView(eLevels(arenaStore a'))h=Some v /\
 lStoreDerived(eLevels(arenaStore a'))h=lStoreDerOfView hashes(eLevels(arenaStore a))v /\
 lDenote(eLevels(arenaStore a'))h=lDenoteView(eLevels(arenaStore a))v /\
 (exists level,lDenote(eLevels(arenaStore a'))h=Some level) /\
 (forall i u,lStoreView(eLevels(arenaStore a))i=Some u -> lStoreView(eLevels(arenaStore a'))i=Some u) /\
 (forall i,LLive(eLevels(arenaStore a))i -> lDenote(eLevels(arenaStore a'))i=lDenote(eLevels(arenaStore a))i) /\
 lNames(eLevels(arenaStore a'))=lNames(eLevels(arenaStore a)) /\
 lScratchOn(eLevels(arenaStore a'))=lScratchOn(eLevels(arenaStore a)).
Proof.
 intros WF Valid;rewrite intern_l_node_checked.
 destruct(lStoreInternChecked hashes(eLevels(arenaStore a))v)as[[found levels]|]eqn:Checked;[|discriminate].
 intro Run;injection Run as Same State;subst found a'.
 exact(l_checked_spec hashes(eLevels(arenaStore a))rank v h levels WF Valid Checked).
Qed.

End AguaLArenaTypedLevelInternState.
Print Assumptions AguaLArenaTypedLevelInternState.intern_l_node_checked.
Print Assumptions AguaLArenaTypedLevelInternState.intern_l_node_failure.
Print Assumptions AguaLArenaTypedLevelInternState.intern_l_node_fields.
Print Assumptions AguaLArenaTypedLevelInternState.intern_l_node_spec.
