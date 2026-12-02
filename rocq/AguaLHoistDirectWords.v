(** A constructor emits its physical name word before recursive children.
    Reading those words gives the exact semantic direct-name contribution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLHoistHandleModel.
Import ListNotations X64Words AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLHoistDirectWords.
Definition directWords node:=match node with NodeConst key _|NodeProj key _ _=>[key]|_=>[]end.
Definition Decodes(names:word->option Name)key name:=names key=Some name.
Theorem source names node added:AguaLHoistHandleModel.direct names node=Some added->
 Forall2(Decodes names)(directWords node)added.
Proof.
 destruct node;cbn[AguaLHoistHandleModel.direct directWords];intro Direct;
 try solve[injection Direct as Equal;subst added;constructor].
 all:match type of Direct with context[option_map _ (?reader ?key)]=>destruct(reader key)as[name|]eqn:Found;cbn[option_map]in Direct;[|discriminate]end.
 all:injection Direct as <-;constructor;[exact Found|constructor].
Qed.
End AguaLHoistDirectWords.
Print Assumptions AguaLHoistDirectWords.source.
