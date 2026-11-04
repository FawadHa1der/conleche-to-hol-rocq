(** Exactly the source fragment with no Call constructor. It includes all
    data commands, Return/Stop, Break and unrestricted nested control. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import AguaL AguaLCompileContext AguaLCompileValues AguaLDataStatements AguaLAllocationUses.
Import AguaLCompileContext AguaLCompileValues AguaLDataStatements AguaLAllocationUses.
Set Implicit Arguments.
Module AguaLNoCallStatements.
Inductive NoCallStatement : AguaL.stmt -> Prop :=
| NData s : DataStatement s -> NoCallStatement s
| NBreak : NoCallStatement AguaL.Break
| NReturn es : NoCallStatement (AguaL.Return es)
| NAbort e : NoCallStatement (AguaL.Stop e)
| NSequence a b : NoCallStatement a -> NoCallStatement b -> NoCallStatement (AguaL.Seq a b)
| NIf condition a b : NoCallStatement a -> NoCallStatement b -> NoCallStatement (AguaL.Ite condition a b)
| NWhile condition body : NoCallStatement body -> NoCallStatement (AguaL.While condition body).
Lemma no_call_no_tail c a b : NoCallStatement a -> tailCode c a b=None.
Proof. intro NoCall; destruct NoCall; try reflexivity; apply data_statement_no_tail,H. Qed.
Theorem no_call_complete s : stmtCalls s=false -> NoCallStatement s.
Proof.
  induction s; intro NoCall; try solve [apply NData; constructor]; try solve [apply NBreak|apply NReturn|apply NAbort].
  all: cbn [stmtCalls] in NoCall; try discriminate.
  - apply orb_false_iff in NoCall; destruct NoCall; apply NSequence; auto.
  - apply orb_false_iff in NoCall; destruct NoCall; apply NIf; auto.
  - apply NWhile; auto.
Qed.
Print Assumptions no_call_complete.
End AguaLNoCallStatements.
