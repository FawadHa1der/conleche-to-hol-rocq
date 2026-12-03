(** The concrete AState and its level-list entry point, following pinned
    ConRon/Arena/Monad.lean. Every state field is represented explicitly.
    mixHash remains a quantified interpretation of the upstream primitive.
    Error payloads use the port's String representation; the capacity branch
    is native, and a dangling view is internal, exactly as in the source.
    This module makes no claim that arbitrary state values satisfy CoreS. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedCoreState.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedCoreState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedState.

Inductive CheckError :=
| NotImplemented (what:string)
| Invalid (what:string)
| Internal (message:string)
| Native (what:string).
Inductive ArenaResult (A:Type) :=
| ArenaOK (value:A)
| ArenaError (error:CheckError).
Arguments ArenaOK {A} _.
Arguments ArenaError {A} _.

Record AState := MakeAState {
 arenaStore:EStore; arenaMemos:Memos; arenaCaches:Caches; arenaPins:Pins
}.
Definition AM (A:Type) := AState -> ArenaResult(A*AState).
Definition initialState (store:EStore) := MakeAState store emptyMemos emptyCaches emptyPins.
Definition withArenaStore (a:AState) (store:EStore) :=
 MakeAState store (arenaMemos a)(arenaCaches a)(arenaPins a).
Definition withArenaLists (a:AState) (lss:LsStore) :=
 withArenaStore a (withELists(arenaStore a)lss).
Definition arenaPure {A} (value:A) : AM A := fun a=>ArenaOK(value,a).
Definition arenaFail {A} (error:CheckError) : AM A := fun _=>ArenaError error.
Definition arenaBind {A B} (m:AM A) (f:A->AM B) : AM B := fun a=>
 match m a with ArenaOK(value,a')=>f value a' | ArenaError error=>ArenaError error end.

Definition viewLs (h:handle LevelsKind) : AM LsNodeView := fun a=>
 match lsStoreView(eLists(arenaStore a))h with
 | Some v=>ArenaOK(v,a)
 | None=>ArenaError(Internal "arena: dangling level-list handle")
 end.

(** Probe before the capacity guard. A full table can still return a hit.
    The miss branch executes EStore.internLevels, preserving the same state
    fields as the source's temporary empty assignments and final set. *)
Definition internLsNode (mixHash:word->word->word) (key:LsNodeView) : AM(handle LevelsKind) := fun a=>
 let lss:=eLists(arenaStore a) in
 match lsStoreFind lss key with
 | Some h=>ArenaOK(h,a)
 | None=>let selected:=if lsScratchOn lss then lsScr lss else lsPers lss in
   if Z.of_nat(List.length(nodes selected))<?67108864 then
     let '(store,h):=eStoreInternLevels mixHash (arenaStore a) key in
     ArenaOK(h,withArenaStore a store)
   else ArenaError(Native "arena: level-list array full")
 end.

Theorem with_arena_lists_self a:
 withArenaLists a (eLists(arenaStore a))=a.
Proof. destruct a as [[lss p s on] memos caches pins];reflexivity. Qed.

Theorem intern_ls_node_checked mixHash key a:
 internLsNode mixHash key a=
 match lsStoreInternChecked mixHash(eLists(arenaStore a))key with
 | Some(h,lss)=>ArenaOK(h,withArenaLists a lss)
 | None=>ArenaError(Native "arena: level-list array full")
 end.
Proof.
 unfold internLsNode,lsStoreInternChecked.
 destruct(lsStoreFind(eLists(arenaStore a))key)as[h|];[rewrite with_arena_lists_self;reflexivity|].
 destruct(lsScratchOn(eLists(arenaStore a)));cbn beta iota zeta;
 [destruct(Z.of_nat(List.length(nodes(lsScr(eLists(arenaStore a)))))<?67108864)
 |destruct(Z.of_nat(List.length(nodes(lsPers(eLists(arenaStore a)))))<?67108864)];
 try reflexivity;unfold eStoreInternLevels;
 destruct(lsStoreIntern mixHash(eLists(arenaStore a))key)as[lss h];reflexivity.
Qed.

Theorem intern_ls_node_success mixHash key a h lss:
 lsStoreInternChecked mixHash(eLists(arenaStore a))key=Some(h,lss) ->
 internLsNode mixHash key a=ArenaOK(h,withArenaLists a lss).
Proof. intro Run;rewrite intern_ls_node_checked,Run;reflexivity. Qed.

Theorem intern_ls_node_failure mixHash key a:
 lsStoreInternChecked mixHash(eLists(arenaStore a))key=None <->
 internLsNode mixHash key a=ArenaError(Native "arena: level-list array full").
Proof.
 rewrite intern_ls_node_checked.
 destruct(lsStoreInternChecked mixHash(eLists(arenaStore a))key)as[[h lss]|];
 split;intro Result;try discriminate;reflexivity.
Qed.

Theorem intern_ls_node_fields mixHash key a h a':
 internLsNode mixHash key a=ArenaOK(h,a') ->
 arenaMemos a'=arenaMemos a /\ arenaCaches a'=arenaCaches a /\ arenaPins a'=arenaPins a /\
 ePers(arenaStore a')=ePers(arenaStore a) /\ eScr(arenaStore a')=eScr(arenaStore a) /\
 eScratchOn(arenaStore a')=eScratchOn(arenaStore a) /\
 lsLevels(eLists(arenaStore a'))=lsLevels(eLists(arenaStore a)) /\
 lsScratchOn(eLists(arenaStore a'))=lsScratchOn(eLists(arenaStore a)).
Proof.
 rewrite intern_ls_node_checked.
 destruct(lsStoreInternChecked mixHash(eLists(arenaStore a))key)as[[h' lss]|]eqn:Run;[|discriminate].
 intro Result;injection Result as Handle State;subst h' a'.
 destruct(ls_store_intern_checked_preserves_levels mixHash(eLists(arenaStore a))key h lss Run)as[Levels On].
 repeat split;try reflexivity;assumption.
Qed.

(* The seven fields of ConAgua/Arena/StrLitBase.lean LsStep. *)
Record LsStep (a a':AState) : Prop := MakeLsStep {
 stepCaches:arenaCaches a'=arenaCaches a;
 stepPins:arenaPins a'=arenaPins a;
 stepPers:ePers(arenaStore a')=ePers(arenaStore a);
 stepScr:eScr(arenaStore a')=eScr(arenaStore a);
 stepLevels:lsLevels(eLists(arenaStore a'))=lsLevels(eLists(arenaStore a));
 stepView:forall h v,lsStoreView(eLists(arenaStore a))h=Some v ->
  lsStoreView(eLists(arenaStore a'))h=Some v;
 stepOn:eScratchOn(arenaStore a')=eScratchOn(arenaStore a)
}.

Theorem intern_ls_node_step mixHash key a h a':
 internLsNode mixHash key a=ArenaOK(h,a') -> LsStep a a'.
Proof.
 intro Run.
 destruct(intern_ls_node_fields mixHash key a h a' Run)
  as(Memos & Caches & Pins & Pers & Scr & On & Levels & LsOn).
 constructor;try assumption.
 rewrite intern_ls_node_checked in Run.
 destruct(lsStoreInternChecked mixHash(eLists(arenaStore a))key)as[[h' lss]|]eqn:Checked;[|discriminate].
 injection Run as Handle State;subst h' a'.
 intros i v View.
 eapply ls_store_intern_checked_preserves_view;[exact Checked|exact View].
Qed.

End AguaLArenaTypedState.
Print Assumptions AguaLArenaTypedState.intern_ls_node_checked.
Print Assumptions AguaLArenaTypedState.intern_ls_node_failure.
Print Assumptions AguaLArenaTypedState.intern_ls_node_fields.
Print Assumptions AguaLArenaTypedState.intern_ls_node_step.
