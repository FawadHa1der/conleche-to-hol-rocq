(** Finite runtime meanings have exactly the children selected by lv_node.
    Node functionality yields inversion without a hypothetical decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaNameSyntax
 AguaLArenaNameMemorySyntax AguaLArenaNameDenotationProof AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelFunctional.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaNameSyntax
 AguaLArenaNameMemorySyntax AguaLArenaNameDenotationProof AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelFunctional.
Unset Implicit Arguments.
Module AguaLRuntimeLevelShape.
Definition LevelNodeMeaning levels m node value:=match node with
 |NodeZero=>value=Syntax.LZero
 |NodeSucc child=>exists a,value=Syntax.LSucc a/\RuntimeLevelRead levels m child a
 |NodeMax lhs rhs=>exists a b,value=Syntax.LMax a b/\RuntimeLevelRead levels m lhs a/\RuntimeLevelRead levels m rhs b
 |NodeIMax lhs rhs=>exists a b,value=Syntax.LIMax a b/\RuntimeLevelRead levels m lhs a/\RuntimeLevelRead levels m rhs b
 |NodeParam pointer=>exists name,value=Syntax.LParam name/\FrontNameMeaning m pointer name end.
Theorem runtime_level_read_node levels m handle value:
 RuntimeLevelRead levels m handle value->forall node,RuntimeLevelNode levels m handle node->LevelNodeMeaning levels m node value.
Proof.
 intro Read;destruct Read;intros node Node;
 pose proof(runtime_level_node_functional _ _ _ _ _ H Node)as Same;subst node;cbn[LevelNodeMeaning];eauto 8.
Qed.
Theorem runtime_front_name_unique names m handle a b:
 NameStores names m->FrontNameMeaning m handle a->FrontNameMeaning m handle b->a=b.
Proof.
 intros Stores[af A][bf B].
 pose proof(name_memory_syntax_sound names m af handle a Stores A)as DA.
 pose proof(name_memory_syntax_sound names m bf handle b Stores B)as DB.
 pose proof(name_denotes_unique names handle _ _ DA DB)as Same.
 apply(f_equal nameToSyntax)in Same;now rewrite !syntax_name_roundtrip in Same.
Qed.
Theorem runtime_level_read_unique names levels m handle a b:
 NameStores names m->RuntimeLevelRead levels m handle a->RuntimeLevelRead levels m handle b->a=b.
Proof.
 intros Stores A;revert b;induction A;intros other B;
 pose proof(runtime_level_read_node _ _ _ _ B _ H)as Shape;cbn[LevelNodeMeaning]in Shape.
 - symmetry;exact Shape.
 - destruct Shape as[otherValue[-> Read]];f_equal;apply IHA;exact Read.
 - destruct Shape as[x[y[-> [Left Right]]]];f_equal;[apply IHA1;exact Left|apply IHA2;exact Right].
 - destruct Shape as[x[y[-> [Left Right]]]];f_equal;[apply IHA1;exact Left|apply IHA2;exact Right].
 - destruct Shape as[name'[-> Read]];f_equal;eapply runtime_front_name_unique;eassumption.
Qed.
End AguaLRuntimeLevelShape.
Print Assumptions AguaLRuntimeLevelShape.runtime_level_read_unique.
