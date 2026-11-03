(** Successful source comparison conditions, through every optimized or
    stack-fallback compileC path, to the actual branch destination. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64BranchHoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompileExpr AguaLCompilerBool AguaLCompilerCmp AguaLExprFacts AguaLExprContract
  AguaLGen AguaLGenContract AguaLGenCompare AguaLGenCorrect AguaLCompileCond
  AguaLCondComparePrimitive AguaLCondFallback.
Import ListNotations X64Words X64 X64Parse X64Hoare X64BranchHoare X64Frames X64RegFrame X64FullFrame
  AguaLCompileExpr AguaLCompilerBool AguaLCompilerCmp AguaLExprFacts
  AguaLGen AguaLGenCompare AguaLGenCorrect AguaLCompileCond AguaLCondFallback.
Set Implicit Arguments.
Module AguaLCondCompare.
Lemma branchCC_test cc pol f : test (branchCC pol cc) f=Bool.eqb (test cc f) pol.
Proof. destruct pol; cbn [branchCC]; rewrite ?test_negCC; destruct (test cc f); reflexivity. Qed.
Lemma compile_compare_code c fn pool path op a b pol target k :
  compileC c fn pool path (AguaL.Compare op a b) pol target k=
  match genCmp (core c) op a b (gen c a) (gen c b) pool with
  | Some (cc,prefix)=>prefix++[jcc (branchCC pol cc) target]
  | None=>comparePrefix (core c) a b k++[jcc (branchCC pol (cmpCC op)) target] end.
Proof.
  cbn [compileC]; destruct (genCmp (core c) op a b (gen c a) (gen c b) pool) as [[cc prefix]|]; [reflexivity|].
  unfold comparePrefix; destruct (cmpSimple (core c) b).
  - repeat rewrite <-app_assoc; reflexivity.
  - unfold AguaLCondComparePrimitive.reloadCompare,tmp; repeat rewrite <-app_assoc; reflexivity.
Qed.
Theorem compile_compare_correct c w l fn path op a b dst fr pol target k budget d va vb :
  AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Ok vb ->
  AguaLExprContract.Pre (core c) w l d (AguaL.CmpW op a b) k budget ->
  AguaLGenContract.Pre c w l d (AguaL.CmpW op a b) dst fr ->
  (forall r,scratch r -> AguaLGenContract.allowed dst fr r) ->
  BranchTriple (compileC c fn (dst::fr) path (AguaL.Compare op a b) pol target k) target
    (Bool.eqb (AguaL.evalCmp op va vb) pol) (fun t=>t=d)
    (fun t=>FullFrame (AguaLGenContract.allowed dst fr)
      (AguaLExprContract.footprint (core c) d (AguaL.CmpW op a b) k) d t).
Proof.
  intros EA EB EP GP Scratch.
  destruct (AguaLExprContract.pre_layouts EP) as [LA LB].
  rewrite compile_compare_code.
  destruct (genCmp (core c) op a b (gen c a) (gen c b) (dst::fr)) as [[cc prefix]|] eqn:G.
  - eapply prefix_flags_branch.
    eapply triple_weaken; [intros t Same; exact Same| |eapply genCmp_correct;
      [apply gen_correct,LA|apply gen_correct,LB|exact EA|exact EB|exact G|exact GP]].
    intros out [Frame Value]; split; [apply full_from_register,Frame|rewrite branchCC_test,Value; reflexivity].
  - eapply prefix_flags_branch.
    eapply triple_weaken; [intros t Same; exact Same| |eapply comparePrefix_correct;
      [exact EA|exact EB|exact EP]].
    intros out [Frame Value]; split; [eapply full_from_memory; [exact Scratch|exact Frame]|rewrite branchCC_test,Value; reflexivity].
Qed.
Print Assumptions compile_compare_correct.
End AguaLCondCompare.
