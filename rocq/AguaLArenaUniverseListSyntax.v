(** Universe lists are decoded by traversing the exact physical pool
    handles with the already defined concrete name/level readers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback.
Import ListNotations X64Words AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback.
Unset Implicit Arguments.
Module AguaLArenaUniverseListSyntax.
Fixpoint readUniverseHandles(read:word->option Syntax.Level)(handles:list word):option(list Syntax.Level):=
 match handles with|[]=>Some[]|h::rest=>match read h,readUniverseHandles read rest with
 |Some u,Some us=>Some(u::us)|_,_=>None end end.
Definition denoteMemoryUniverseList levels m nameFuel levelFuel h:=match physicalUniverseListView m h with
 |Some handles=>readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)handles
 |None=>None end.
Definition denoteUniverseList graph read h:=match universeListView graph h with
 |Some handles=>readUniverseHandles read handles|None=>None end.
Theorem universe_list_syntax_readback graph levels m nameFuel levelFuel h:UniverseListsObserved graph m->
 denoteMemoryUniverseList levels m nameFuel levelFuel h=
 denoteUniverseList graph(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)h.
Proof. intro Observed;unfold denoteMemoryUniverseList,denoteUniverseList;rewrite(universe_list_view_readback _ _ _ Observed);reflexivity. Qed.
Theorem read_universe_handles_spec read handles values:readUniverseHandles read handles=Some values<->
 Forall2(fun h value=>read h=Some value)handles values.
Proof.
 revert values;induction handles as[|h rest IH];intro values;cbn[readUniverseHandles];split.
 - intro H;injection H as Same;subst values;constructor.
 - intro H;inversion H;reflexivity.
 - destruct(read h)as[u|]eqn:Head;[|discriminate].
   destruct(readUniverseHandles read rest)as[vs|]eqn:Tail;[|discriminate].
   intro H;injection H as Same;subst values;constructor;[exact Head|apply IH;reflexivity].
 - intro H;inversion H as[|h' u rest' vs Head Tail];subst.
   rewrite Head,(proj2(IH vs)Tail);reflexivity.
Qed.
Theorem read_universe_handles_preserved before after handles values:
 (forall h value,before h=Some value->after h=Some value)->
 readUniverseHandles before handles=Some values->readUniverseHandles after handles=Some values.
Proof.
 intros Preserve Read;apply read_universe_handles_spec in Read;apply read_universe_handles_spec.
 induction Read;constructor;[apply Preserve;exact H|exact IHRead].
Qed.
Theorem universe_list_syntax_extend graph graph' read read' h values:
 UniverseListViewsExtend graph graph'->(forall h value,read h=Some value->read' h=Some value)->
 denoteUniverseList graph read h=Some values->denoteUniverseList graph' read' h=Some values.
Proof.
 intros Extend Preserve;unfold denoteUniverseList;destruct(universeListView graph h)as[handles|]eqn:View;[|discriminate].
 rewrite(Extend _ _ View);apply read_universe_handles_preserved;exact Preserve.
Qed.
End AguaLArenaUniverseListSyntax.
Print Assumptions AguaLArenaUniverseListSyntax.universe_list_syntax_extend.
