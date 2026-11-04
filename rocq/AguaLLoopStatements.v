(** The recursively closed command fragment with all data commands, general
    nested loops, break, sequence and conditionals. Calls, returns and abort
    are intentionally separate obligations in the remaining full compiler. *)
From ConLeche Require Import AguaL AguaLCompileContext AguaLCompileValues AguaLIfCommand AguaLDataStatements.
Import AguaLCompileContext AguaLCompileValues AguaLIfCommand AguaLDataStatements.
Set Implicit Arguments.
Module AguaLLoopStatements.
Inductive LoopStatement : AguaL.stmt -> Prop :=
| LData s : DataStatement s -> LoopStatement s
| LBreak : LoopStatement AguaL.Break
| LSequence a b : LoopStatement a -> LoopStatement b -> LoopStatement (AguaL.Seq a b)
| LIf condition a b : LoopStatement a -> LoopStatement b -> LoopStatement (AguaL.Ite condition a b)
| LWhile condition body : LoopStatement body -> LoopStatement (AguaL.While condition body).
Lemma loop_no_tail c a b : LoopStatement a -> tailCode c a b=None.
Proof. intro Loop; destruct Loop; try reflexivity; apply data_statement_no_tail,H. Qed.
Lemma loop_no_abort c a b : LoopStatement a -> specialAbortIte c a b=false.
Proof. intro Loop; destruct Loop; try reflexivity; apply data_statement_no_abort,H. Qed.
End AguaLLoopStatements.
