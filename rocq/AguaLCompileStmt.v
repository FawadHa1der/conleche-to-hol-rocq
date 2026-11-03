(** Complete compileS computation at the pinned ConAgua revision. Every
    command and optimization selector emits actual instructions, including
    tail calls, result ABI, tier caching, all stores, copies and scans.
    This definition alone is not the command refinement theorem. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLCompileBlocks.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLCompileBlocks.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileStmt.
Definition cachedVariable c x := match tierVariable c with Some y=>Nat.eqb y x|None=>false end.
Definition evalStore c i e := let ctx:=exprContext c in match loadInto (leafContext ctx) RDX e with
  | Some code=>compileE ctx i 0++code
  | None=>compileE ctx i 0++[movMR (tmp ctx 0) RAX]++compileE ctx e 1++[movRR RDX RAX;movRM RAX (tmp ctx 0)] end.
Definition storeCode ln bs := chkR RAX ln++[movRM RCX bs;movMR (Addr RCX (Some (RAX,Sc8)) 0) RDX].
Definition st32Code ln bs := chkR RAX ln++[movRM RCX bs;Instruction (Mov32 (Mem (Addr RCX (Some (RAX,Sc4)) 0)) (Reg RDX))].
Definition loadTier c t := match loadInto (leafContext (exprContext c)) RCX t with Some code=>code|None=>[Instruction (Jump "ca_error"%string)] end.
Definition compileSet c x e := let ctx:=exprContext c in if cachedVariable c x then compileE ctx e 0++tregSet++[storeRax c x] else
  match genSet c x e with Some code=>code|None=>match setInPlace c x e with Some d=>[d]|None=>
    match lookupAlloc x (allocation c) with
    | Some r=>match loadInto (leafContext ctx) r e with Some code=>code|None=>compileE ctx e 0++[movRR r RAX] end
    | None=>match simpleOp (leafContext ctx) e with
      | Some (Imm k)=>[Instruction (Mov64 (Mem (slot RSP (8*Z.of_nat x))) (Imm k))]
      | _=>compileE ctx e 0++[movMR (slot RSP (8*Z.of_nat x)) RAX] end end end end.
Definition compileWordStore c a i e := match genSt64 c a i e with Some code=>code|None=>evalStore c i e++
  storeCode (slot R15 (tWordLength (tab c) (AguaL.tier0 a))) (slot R15 (tWordBase (tab c) (AguaL.tier0 a))) end.
Definition compileTierStore c a t i e := let ctx:=exprContext c in let gc:=genContext c in
  match (if isT ctx t then genSt c (tdesc RSI (tWordLength (tab c) (AguaL.tier0 a)))
      (tdesc RSI (tWordBase (tab c) (AguaL.tier0 a))) (minimumTier gc a) (checkTier gc a t i (minimumTier gc a)) i e (pool c) else None) with
  | Some code=>code
  | None=>evalStore c i e++(if isT ctx t then
      storeCode (tdesc RSI (tWordLength (tab c) (AguaL.tier0 a))) (tdesc RSI (tWordBase (tab c) (AguaL.tier0 a)))
    else loadTier c t++tierDesc RCX++storeCode (tdesc RCX (tWordLength (tab c) (AguaL.tier0 a))) (tdesc RCX (tWordBase (tab c) (AguaL.tier0 a)))) end.
Definition compilePackedStore c a t i e := let ctx:=exprContext c in evalStore c i e++
  (if isT ctx t then st32Code (tdesc RSI (tHalfLength (tab c) (AguaL.tier0 a))) (tdesc RSI (tWordBase (tab c) (AguaL.tier0 a)))
   else match t with
    | AguaL.Const u=>st32Code (slot R15 (tHalfLength (tab c) (AguaL.tierA a u))) (slot R15 (tWordBase (tab c) (AguaL.tierA a u)))
    | _=>loadTier c t++tierDesc RCX++st32Code (tdesc RCX (tHalfLength (tab c) (AguaL.tier0 a))) (tdesc RCX (tWordBase (tab c) (AguaL.tier0 a))) end).
Definition compileCondition c path condition pol target := compileC (genContext c) (functionName c) (pool c) path condition pol target 0.
Fixpoint compileS c path s : list directive := match s with
  | AguaL.Skip=>[]
  | AguaL.Assign x e=>compileSet c x e
  | AguaL.St8 a i e=>evalStore c i e++chkR RAX (slot R15 (tByteLength (tab c) a))++
      [movRM RCX (slot R15 (tByteBase (tab c) a));Instruction (Mov8 (Addr RCX (Some (RAX,Sc1)) 0) RDX)]
  | AguaL.St64 a i e=>compileWordStore c a i e
  | AguaL.Seq s t=>match tailCode c s t with Some code=>code|None=>
      compileS c (child path 1) s++compileS (withFacts c (postF (boundsFacts c) s)) (child path 2) t end
  | AguaL.Ite condition s t=>
    let general:=compileCondition c (child path 3) condition false (label c path "E"%string)++
      compileS (withFacts c (option_map (fun f=>condAll f condition true) (boundsFacts c))) (child path 4) s++
      [Instruction (Jump (label c path "X"%string));Label (label c path "E"%string)]++
      compileS (withFacts c (option_map (fun f=>condAll f condition false) (boundsFacts c))) (child path 5) t++[Label (label c path "X"%string)] in
    match s,t with AguaL.Stop (AguaL.Const k),AguaL.Skip=>
      if eqb k (W 0) then compileCondition c (child path 3) condition true "ca_error"%string
      else if rbxFree c then [movRI RBX k]++compileCondition c (child path 3) condition true "ca_abort"%string else general
    | _,_=>general end
  | AguaL.While condition s=>[Label (label c path "H"%string)]++
      compileCondition (withFacts c (headF (boundsFacts c) s)) (child path 3) condition false (label c path "X"%string)++
      compileS (withBreakFacts c (label c path "X"%string) (option_map (fun f=>condAll f condition true) (headF (boundsFacts c) s))) (child path 6) s++
      burnFuel++[Instruction (Jump (label c path "H"%string));Label (label c path "X"%string)]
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
  | AguaL.Copy64 d di a si n=>copy64Code c path d di a si n
  | AguaL.Copy8W d di a si n=>copy8wCode c path d di a si n
  | AguaL.Scan8 x a i e classes=>scan8Code c path a i e classes++(if cachedVariable c x then tregSet else [])++[storeRax c x]
  | AguaL.St32T a t i e=>compilePackedStore c a t i e end.
End AguaLCompileStmt.
