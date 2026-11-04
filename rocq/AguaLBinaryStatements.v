(** Computationally efficient label paths for the exact statement compiler.
    The equality theorem reuses the complete established machine proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLCompileBlocks AguaLCompileStmt AguaLBinaryLabels AguaLBinaryCondition AguaLBinaryBlocks.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLCompileBlocks AguaLCompileStmt AguaLBinaryLabels AguaLBinaryCondition AguaLBinaryBlocks.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLBinaryStatements.
Definition compileBinaryCondition c path condition pol target := compileBinaryC (genContext c) (functionName c) (pool c) path condition pol target 0.
Fixpoint compileBinaryS c path s : list directive := match s with
  | AguaL.Skip=>[]
  | AguaL.Assign x e=>compileSet c x e
  | AguaL.St8 a i e=>evalStore c i e++chkR RAX (slot R15 (tByteLength (tab c) a))++
      [movRM RCX (slot R15 (tByteBase (tab c) a));Instruction (Mov8 (Addr RCX (Some (RAX,Sc1)) 0) RDX)]
  | AguaL.St64 a i e=>compileWordStore c a i e
  | AguaL.Seq s t=>match tailCode c s t with Some code=>code|None=>
      compileBinaryS c (binaryChild path 1) s++compileBinaryS (withFacts c (postF (boundsFacts c) s)) (binaryChild path 2) t end
  | AguaL.Ite condition s t=>
    let general:=compileBinaryCondition c (binaryChild path 3) condition false (binaryLabel c path "E"%string)++
      compileBinaryS (withFacts c (option_map (fun f=>condAll f condition true) (boundsFacts c))) (binaryChild path 4) s++
      [Instruction (Jump (binaryLabel c path "X"%string));Label (binaryLabel c path "E"%string)]++
      compileBinaryS (withFacts c (option_map (fun f=>condAll f condition false) (boundsFacts c))) (binaryChild path 5) t++[Label (binaryLabel c path "X"%string)] in
    match s,t with AguaL.Stop (AguaL.Const k),AguaL.Skip=>
      if eqb k (W 0) then compileBinaryCondition c (binaryChild path 3) condition true "ca_error"%string
      else if rbxFree c then [movRI RBX k]++compileBinaryCondition c (binaryChild path 3) condition true "ca_abort"%string else general
    | _,_=>general end
  | AguaL.While condition s=>[Label (binaryLabel c path "H"%string)]++
      compileBinaryCondition (withFacts c (headF (boundsFacts c) s)) (binaryChild path 3) condition false (binaryLabel c path "X"%string)++
      compileBinaryS (withBreakFacts c (binaryLabel c path "X"%string) (option_map (fun f=>condAll f condition true) (headF (boundsFacts c) s))) (binaryChild path 6) s++
      burnFuel++[Instruction (Jump (binaryLabel c path "H"%string));Label (binaryLabel c path "X"%string)]
  | AguaL.Break=>[Instruction (Jump (breakLabel c))]
  | AguaL.Return es=>(match retDirect c es (resultCount c) with Some code=>code|None=>
      compileArgs c 0 es++loadRes c (List.length es) 0 (resultCount c) end)++[Instruction (Jump (returnLabel c))]
  | AguaL.Call xs f args=>(if (List.length args<=?List.length argRegs)%nat then compileRegArgs c (pool c) argRegs args
      else compileArgs c 0 args++[Instruction (Lea RSI (tmp (exprContext c) 0))])++burnFuel++
      [Instruction (Call (functionLabel f))]++storeRes (tab c) (firstn (functionResults c f) xs) 0++zeroVars (skipn (functionResults c f) xs)
  | AguaL.Stop e=>match e with AguaL.Const k=>if eqb k (W 0) then [Instruction (Jump "ca_error"%string)] else
      compileE (exprContext c) e 0++[movRR RBX RAX;Instruction (Jump "ca_abort"%string)]
    | _=>compileE (exprContext c) e 0++[movRR RBX RAX;Instruction (Jump "ca_abort"%string)] end
  | AguaL.GSet g e=>compileE (exprContext c) e 0++[movMR (slot R15 (tGlobal (tab c) g)) RAX]
  | AguaL.St64T a t i e=>compileTierStore c a t i e
  | AguaL.Copy64 d di a si n=>copy64CodeBinary c path d di a si n
  | AguaL.Copy8W d di a si n=>copy8wCodeBinary c path d di a si n
  | AguaL.Scan8 x a i e classes=>scan8CodeBinary c path a i e classes++(if cachedVariable c x then tregSet else [])++[storeRax c x]
  | AguaL.St32T a t i e=>compilePackedStore c a t i e end.

Lemma binary_compile_condition_correct c path condition pol target :
  compileBinaryCondition c (N.of_nat path) condition pol target=compileCondition c path condition pol target.
Proof. unfold compileBinaryCondition,compileCondition; apply binary_condition_correct. Qed.
Theorem binary_statement_correct s ctx path : compileBinaryS ctx (N.of_nat path) s=compileS ctx path s.
Proof.
  revert ctx path; induction s; intros ctx path; cbn [compileBinaryS compileS]; try reflexivity.
  - destruct (tailCode ctx s1 s2); [reflexivity|]. rewrite !binary_child_nat,IHs1,IHs2; reflexivity.
  - rewrite !binary_child_nat,!binary_label_nat,!binary_compile_condition_correct,!IHs1,!IHs2; reflexivity.
  - rewrite !binary_child_nat,!binary_label_nat,!binary_compile_condition_correct,IHs; reflexivity.
  - apply copy64_binary_correct.
  - apply copy8w_binary_correct.
  - rewrite scan8_binary_correct; reflexivity.
Qed.
Print Assumptions binary_statement_correct.
End AguaLBinaryStatements.
