(** Structural cases for the complete source language, keeping already
    proved data-command refinements together and admitting every Call. *)
From ConLeche Require Import AguaL AguaLDataStatements.
Import AguaLDataStatements.
Module AguaLAllStatements.
Inductive AllStatement : AguaL.stmt -> Prop :=
| AData s : DataStatement s -> AllStatement s
| ABreak : AllStatement AguaL.Break
| AReturn es : AllStatement (AguaL.Return es)
| AAbort e : AllStatement (AguaL.Stop e)
| ACall xs f args : AllStatement (AguaL.Call xs f args)
| ASequence a b : AllStatement a -> AllStatement b -> AllStatement (AguaL.Seq a b)
| AIf condition a b : AllStatement a -> AllStatement b -> AllStatement (AguaL.Ite condition a b)
| AWhile condition body : AllStatement body -> AllStatement (AguaL.While condition body).
Theorem all_statements s : AllStatement s.
Proof.
  induction s; try solve [apply AData; constructor]; try solve [apply ABreak|apply AReturn|apply AAbort|apply ACall].
  - apply ASequence; assumption.
  - apply AIf; assumption.
  - apply AWhile; assumption.
Qed.
Print Assumptions all_statements.
End AguaLAllStatements.
