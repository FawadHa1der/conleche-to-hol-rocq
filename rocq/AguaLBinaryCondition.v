(** Binary-path evaluator for the exact conditional compiler, with an
    equality theorem transferring the already proved instruction semantics. *)
From Stdlib Require Import Lists.List Bool.Bool Strings.String Numbers.DecimalString ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLOperands AguaLCompilerCmp
  AguaLCompilerBool AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBinaryLabels.
Import ListNotations X64Words X64 X64Parse AguaLOperands AguaLCompilerCmp
  AguaLCompilerBool AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBinaryLabels.
Open Scope list_scope.
Open Scope bool_scope.
Set Implicit Arguments.
Module AguaLBinaryCondition.
Fixpoint compileBinaryC c fn pool path condition pol target k : list directive :=
  let ctx:=core c in match condition with
  | AguaL.Compare op a b=>match genCmp ctx op a b (gen c a) (gen c b) pool with
    | Some (cc,code)=>code++[jcc (branchCC pol cc) target]
    | None=>match cmpSimple ctx b with
      | Some code=>compileE ctx a k++code++[jcc (branchCC pol (cmpCC op)) target]
      | None=>compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++
          [movRR RCX RAX;movRM RAX (tmp ctx k);Instruction (Cmp (Reg RAX) (RM (Reg RCX)));
           jcc (branchCC pol (cmpCC op)) target] end end
  | AguaL.CAnd a b=>if pol then
      compileBinaryC c fn pool (binaryChild path 7) a false (binaryLocalLabel fn path "S") k++
      compileBinaryC c fn pool (binaryChild path 8) b true target k++[Label (binaryLocalLabel fn path "S")]
    else compileBinaryC c fn pool (binaryChild path 7) a false target k++compileBinaryC c fn pool (binaryChild path 8) b false target k
  | AguaL.COr a b=>if pol then
      compileBinaryC c fn pool (binaryChild path 7) a true target k++compileBinaryC c fn pool (binaryChild path 8) b true target k
    else compileBinaryC c fn pool (binaryChild path 7) a true (binaryLocalLabel fn path "S") k++
      compileBinaryC c fn pool (binaryChild path 8) b false target k++[Label (binaryLocalLabel fn path "S")]
  | AguaL.CNot a=>compileBinaryC c fn pool (binaryChild path 9) a (negb pol) target k end.
Theorem binary_condition_correct condition c fn pool path pol target k :
  compileBinaryC c fn pool (N.of_nat path) condition pol target k=compileC c fn pool path condition pol target k.
Proof.
  revert path pol target; induction condition; intros path pol target; cbn [compileBinaryC compileC]; try reflexivity.
  - destruct pol; rewrite !binary_child_nat,?binary_local_label_nat,!IHcondition1,!IHcondition2; reflexivity.
  - destruct pol; rewrite !binary_child_nat,?binary_local_label_nat,!IHcondition1,!IHcondition2; reflexivity.
  - rewrite binary_child_nat; apply IHcondition.
Qed.
Print Assumptions binary_condition_correct.
End AguaLBinaryCondition.
