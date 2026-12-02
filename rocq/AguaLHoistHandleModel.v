(** Physical-handle visited traversal over the actual expression graph.
    Note order and child order match the original hoist expression arms. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph.
Import ListNotations X64Words AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLHoistHandleModel.
Definition children node:=match node with
 |NodeFvar _ ty|NodeProj _ _ ty=>[ty]
 |NodeApp a b|NodeLam a b|NodeForall a b=>[a;b]
 |NodeLet ty value body=>[ty;value;body]
 |_=>[]end.
Definition direct(names:word->option Name)node:=match node with
 |NodeConst name _|NodeProj name _ _=>option_map(fun value=>[value])(names name)
 |_=>Some[]end.
Inductive Run(names:word->option Name)(graph:exprGraph):list word->list Name->word->list word->list Name->Prop:=
 |hit seen accumulated key:In key seen->Run names graph seen accumulated key seen accumulated
 |fresh seen accumulated key node added finalSeen finalNames:
   ~In key seen->exprView graph key=Some node->direct names node=Some added->
   Runs names graph(key::seen)(accumulated++added)(children node)finalSeen finalNames->
   Run names graph seen accumulated key finalSeen finalNames
with Runs(names:word->option Name)(graph:exprGraph):list word->list Name->list word->list word->list Name->Prop:=
 |done seen accumulated:Runs names graph seen accumulated[]seen accumulated
 |next seen accumulated key rest middleSeen middleNames finalSeen finalNames:
   Run names graph seen accumulated key middleSeen middleNames->
   Runs names graph middleSeen middleNames rest finalSeen finalNames->
   Runs names graph seen accumulated(key::rest)finalSeen finalNames.
Scheme run_induction:=Induction for Run Sort Prop
 with runs_induction:=Induction for Runs Sort Prop.
Combined Scheme mutual_induction from run_induction,runs_induction.
End AguaLHoistHandleModel.
