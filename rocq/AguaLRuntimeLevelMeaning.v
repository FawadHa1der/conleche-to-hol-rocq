(** A finite level interpretation covering both existing arena handles and
    temporary triples created by lh_mk. Each node reader is discharged by
    the actual lv_node implementation and the existing complete stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax AguaLArenaNameMemorySyntax AguaLFrontNameMeaning AguaLFrontLevelMeaning
 AguaLTemporaryLevelCode AguaLTemporaryLevelRecord AguaLTemporaryLevelNode AguaLArenaLevelNodeGraph.
Import ListNotations X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax AguaLArenaNameMemorySyntax AguaLFrontNameMeaning AguaLFrontLevelMeaning
 AguaLTemporaryLevelCode AguaLTemporaryLevelRecord AguaLTemporaryLevelNode AguaLArenaLevelNodeGraph.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelMeaning.
Definition TemporaryNode m handle node:=match node with
 |NodeZero=>TemporaryLevelRecord m handle(W 0)(W 0)(W 0)
 |NodeSucc child=>TemporaryLevelRecord m handle(W 1)child(W 0)
 |NodeMax lhs rhs=>TemporaryLevelRecord m handle(W 2)lhs rhs
 |NodeIMax lhs rhs=>TemporaryLevelRecord m handle(W 3)lhs rhs
 |NodeParam name=>TemporaryLevelRecord m handle(W 4)name(W 0)end.
Definition RuntimeLevelNode levels m handle node:=(exists datum,levelView levels handle=Some(node,datum))\/TemporaryNode m handle node.
Inductive RuntimeLevelRead levels m:word->Syntax.Level->Prop:=
 |runtime_zero handle:RuntimeLevelNode levels m handle NodeZero->RuntimeLevelRead levels m handle Syntax.LZero
 |runtime_succ handle child value:RuntimeLevelNode levels m handle(NodeSucc child)->RuntimeLevelRead levels m child value->RuntimeLevelRead levels m handle(Syntax.LSucc value)
 |runtime_max handle left right a b:RuntimeLevelNode levels m handle(NodeMax left right)->RuntimeLevelRead levels m left a->RuntimeLevelRead levels m right b->RuntimeLevelRead levels m handle(Syntax.LMax a b)
 |runtime_imax handle left right a b:RuntimeLevelNode levels m handle(NodeIMax left right)->RuntimeLevelRead levels m left a->RuntimeLevelRead levels m right b->RuntimeLevelRead levels m handle(Syntax.LIMax a b)
 |runtime_param handle pointer name:RuntimeLevelNode levels m handle(NodeParam pointer)->FrontNameMeaning m pointer name->RuntimeLevelRead levels m handle(Syntax.LParam name).
Theorem runtime_level_from_denotation levels m nf handle tree:
 LevelDenotes Syntax.Name(denoteMemorySyntaxName m nf)levels handle tree->RuntimeLevelRead levels m handle(treeToSyntax tree).
Proof.
 intro Read;induction Read;cbn[treeToSyntax].
 - apply runtime_zero;left;eexists;exact H.
 - eapply runtime_succ;[left;eexists;exact H|exact IHRead].
 - eapply runtime_max;[left;eexists;exact H|exact IHRead1|exact IHRead2].
 - eapply runtime_imax;[left;eexists;exact H|exact IHRead1|exact IHRead2].
 - eapply runtime_param;[left;eexists;exact H|exists nf;exact H0].
Qed.
Theorem runtime_level_from_front levels m handle value:FrontLevelMeaning levels m handle value->RuntimeLevelRead levels m handle value.
Proof.
 intros[nf[lf Read]];unfold denoteSyntaxLevel in Read.
 destruct(denoteLevel Syntax.Name(denoteMemorySyntaxName m nf)levels lf handle)as[tree|]eqn:Tree;[|discriminate].
 injection Read as <-;eapply runtime_level_from_denotation;eapply denote_level_sound;exact Tree.
Qed.
Theorem runtime_level_node_execution p levels fuel s handle node returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelNode levels(heap s)handle node->
 invoke p(exec p fuel)"lv_node"[handle]s=Ok(returned,final)->final=s/\returned=levelNodeValues node.
Proof.
 intros Lookup Stores[[datum Arena]|Temporary]Run.
 - exact(arena_level_node_graph p fuel levels s handle node datum returned final Lookup Stores Arena Run).
 - destruct node;cbn[TemporaryNode levelNodeValues]in *;eapply temporary_level_node with(table:=arenaTagTable);eassumption.
Qed.
End AguaLRuntimeLevelMeaning.
Print Assumptions AguaLRuntimeLevelMeaning.runtime_level_from_front.
Print Assumptions AguaLRuntimeLevelMeaning.runtime_level_node_execution.
