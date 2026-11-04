(** Source bodies whose invoked functions are call-free. This includes all
    statement constructors and actual optimized tail-call patterns. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLDataStatements AguaLNoCallStatements.
Import AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLDataStatements AguaLNoCallStatements.
Set Implicit Arguments.
Module AguaLLeafCallStatements.
Inductive LeafCallStatement p : AguaL.stmt -> Prop :=
| LData s : DataStatement s -> LeafCallStatement p s
| LBreak : LeafCallStatement p AguaL.Break
| LReturn es : LeafCallStatement p (AguaL.Return es)
| LAbort e : LeafCallStatement p (AguaL.Stop e)
| LCall xs f args : (forall fd,AguaL.lookup p f=Some fd -> stmtCalls (AguaL.body fd)=false) -> LeafCallStatement p (AguaL.Call xs f args)
| LSequence a b : LeafCallStatement p a -> LeafCallStatement p b -> LeafCallStatement p (AguaL.Seq a b)
| LIf condition a b : LeafCallStatement p a -> LeafCallStatement p b -> LeafCallStatement p (AguaL.Ite condition a b)
| LWhile condition body : LeafCallStatement p body -> LeafCallStatement p (AguaL.While condition body).
Lemma leaf_call_targets p xs f args : LeafCallStatement p (AguaL.Call xs f args) ->
  forall fd,AguaL.lookup p f=Some fd -> stmtCalls (AguaL.body fd)=false.
Proof. intro Fragment; inversion Fragment; subst; [inversion H|assumption]. Qed.
Lemma tail_code_shape c a b code : tailCode c a b=Some code ->
  exists xs f args es,a=AguaL.Call xs f args /\ b=AguaL.Return es.
Proof. destruct a,b; try discriminate; intros; repeat eexists; reflexivity. Qed.
Theorem no_call_leaf_calls p s : NoCallStatement s -> LeafCallStatement p s.
Proof. intro Fragment; induction Fragment; [apply LData|apply LBreak|apply LReturn|apply LAbort|apply LSequence|apply LIf|apply LWhile]; assumption. Qed.
Print Assumptions leaf_call_targets.
Print Assumptions tail_code_shape.
End AguaLLeafCallStatements.
