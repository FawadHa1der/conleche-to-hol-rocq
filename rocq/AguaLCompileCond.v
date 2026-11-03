(** Exact conditional lowering, including the optimized genCmp selector and
    short-circuit labels. The function name and register pool are the Ctx
    projections used by the upstream definition. *)
From Stdlib Require Import Lists.List Bool.Bool Strings.String Numbers.DecimalString ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLOperands AguaLCompilerCmp
  AguaLCompilerBool AguaLCompileExpr AguaLGen.
Import ListNotations X64Words X64 X64Parse AguaLOperands AguaLCompilerCmp
  AguaLCompilerBool AguaLCompileExpr AguaLGen.
Open Scope list_scope.
Open Scope bool_scope.
Set Implicit Arguments.
Module AguaLCompileCond.
Definition child path digit := (10*path+digit)%nat.
Definition localLabel fn path marker :=
  (".Lca_"++fn++"_"++NilZero.string_of_uint (Nat.to_uint path)++marker)%string.
Definition registerPool (al : list (nat*reg)) (tier : option nat) :=
  [RAX;RCX;RDX]++filter (fun r=>
    negb (existsb (fun xr=>regEq (snd xr) r) al) &&
    negb (regEq r RSI && match tier with Some _=>true | None=>false end)) [R11;R10;R9;R8;RDI;RSI].
Definition branchCC (pol : bool) cc := if pol then cc else negCC cc.
Fixpoint compileC c fn pool path condition pol target k : list directive :=
  let ctx:=core c in match condition with
  | AguaL.Compare op a b=>match genCmp ctx op a b (gen c a) (gen c b) pool with
    | Some (cc,code)=>code++[jcc (branchCC pol cc) target]
    | None=>match cmpSimple ctx b with
      | Some code=>compileE ctx a k++code++[jcc (branchCC pol (cmpCC op)) target]
      | None=>compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++
          [movRR RCX RAX;movRM RAX (tmp ctx k);Instruction (Cmp (Reg RAX) (RM (Reg RCX)));
           jcc (branchCC pol (cmpCC op)) target] end end
  | AguaL.CAnd a b=>if pol then
      compileC c fn pool (child path 7) a false (localLabel fn path "S") k++
      compileC c fn pool (child path 8) b true target k++[Label (localLabel fn path "S")]
    else compileC c fn pool (child path 7) a false target k++compileC c fn pool (child path 8) b false target k
  | AguaL.COr a b=>if pol then
      compileC c fn pool (child path 7) a true target k++compileC c fn pool (child path 8) b true target k
    else compileC c fn pool (child path 7) a true (localLabel fn path "S") k++
      compileC c fn pool (child path 8) b false target k++[Label (localLabel fn path "S")]
  | AguaL.CNot a=>compileC c fn pool (child path 9) a (negb pol) target k end.
End AguaLCompileCond.
