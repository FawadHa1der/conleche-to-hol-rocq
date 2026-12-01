(** Ordinary input expressions and short-circuit guards read exactly the
    same values as their literal ROM specialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInputSpecialization AguaLInputView.
Import ListNotations X64Words AguaL AguaLInputSpecialization AguaLInputView.
Unset Implicit Arguments.
Module AguaLInputEvaluation.
Theorem input_expression input data expression s:
 evalE expression(inputState input data s)=evalE(specializeExpr input data expression)s.
Proof.
 revert s;induction expression;intro s;cbn[specializeExpr evalE];try reflexivity.
 all:try(rewrite IHexpression1,IHexpression2;reflexivity).
 all:try(rewrite IHexpression;reflexivity).
 - destruct(Nat.eqb n input)eqn:Same;cbn[evalE];rewrite IHexpression;
   unfold ld8,ldc,inputState,inputMemory;cbn[heap bytes];rewrite Same;reflexivity.
 - unfold len8,inputState,inputMemory;cbn[heap bytes];destruct(Nat.eqb n input);reflexivity.
 - rewrite IHexpression;unfold ld8x8;cbn[inputState heap];rewrite input_source;reflexivity.
Qed.
Theorem input_condition input data condition s:
 evalC condition(inputState input data s)=evalC(specializeCond input data condition)s.
Proof.
 induction condition;cbn[specializeCond evalC].
 - rewrite !input_expression;reflexivity.
 - rewrite IHcondition1,IHcondition2;reflexivity.
 - rewrite IHcondition1,IHcondition2;reflexivity.
 - rewrite IHcondition;reflexivity.
Qed.
Theorem input_arguments input data expressions s:
 evalArgs expressions(inputState input data s)=evalArgs(map(specializeExpr input data)expressions)s.
Proof. induction expressions;cbn[evalArgs map];[reflexivity|rewrite input_expression,IHexpressions;reflexivity]. Qed.
Theorem input_array input data array s:
 evalWarr array(inputState input data s)=evalWarr(specializeArray input data array)s.
Proof. destruct array;cbn[evalWarr specializeArray];[reflexivity|rewrite input_expression;reflexivity]. Qed.
End AguaLInputEvaluation.
Print Assumptions AguaLInputEvaluation.input_condition.
