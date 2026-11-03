(** Exact argument, assignment-target and result-register lowering helpers
    used by compileS at the pinned compiler revision. No helper is a machine
    primitive: every output is a list of concrete x64 instructions. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs AguaLCompilerLeaf AguaL AguaLOperands AguaLCompileExpr AguaLGen AguaLCompileContext.
Import ListNotations X64Words X64 X64Parse X64Proofs AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGen AguaLCompileContext.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileValues.
Fixpoint compileArgs c i es := match es with
  | []=>[]|e::es=>compileE (exprContext c) e i++[movMR (tmp (exprContext c) i) RAX]++compileArgs c (i+1)%nat es end.
Fixpoint readsReg al r e := match e with
  | AguaL.Var x=>match lookupAlloc x al with Some s=>regEq s r|None=>false end
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>readsReg al r a || readsReg al r b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>readsReg al r i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>readsReg al r t || readsReg al r i
  | AguaL.Len64T _ t=>readsReg al r t | _=>false end.
Definition genInto c r fr e := if readsReg (allocation c) r e then
  if containsReg RAX fr then option_map (fun code=>code++[movRR r RAX]) (gen (genContext c) e RAX (without RAX fr)) else None
  else gen (genContext c) e r fr.
Definition valInto c r fr e := match genInto c r fr e with Some code=>code|None=>
  match loadInto (leafContext (exprContext c)) r e with Some code=>code|None=>compileE (exprContext c) e 0++[movRR r RAX] end end.
Definition valRax c fr e := match gen (genContext c) e RAX fr with Some code=>code|None=>compileE (exprContext c) e 0 end.
Fixpoint retRegs c fr i es := match es with
  | []=>[]|e::es=>valInto c (resReg i) (without (resReg i) fr) e++retRegs c (without (resReg i) fr) (i+1)%nat es end.
Fixpoint retSafe al e0 i es := match es with
  | []=>true|_::es=>negb (existsb (readsReg al (resReg i)) (e0::es)) && retSafe al e0 (i+1)%nat es end.
Definition retOk al es n := match es with
  | []=>(n<=?maxRes)%nat|e0::rest=>(n<=?maxRes)%nat && (List.length es<=?n)%nat && retSafe al e0 1 rest end.
Fixpoint retFree fr i (es : list AguaL.expr) := match es with
  | []=>fr|_::es=>retFree (without (resReg i) fr) (i+1)%nat es end.
Fixpoint zeroRes i n := match n with
  | O=>[]|Datatypes.S n=>movRI (resReg i) (W 0)::zeroRes (i+1)%nat n end.
Definition retDirect c es n := if retOk (allocation c) es n then Some (match es with
  | []=>zeroRes 0 n|e0::rest=>retRegs c (pool c) 1 rest++
      valRax c (without RAX (retFree (pool c) 1 rest)) e0++zeroRes (List.length es) (n-List.length es)%nat end) else None.
Definition burnFuel := [Instruction (Bin Sub (Reg R14) (Imm 1));jcc CB "ca_exhausted"%string].
Fixpoint loadRes c k i n := match n with
  | O=>[]|Datatypes.S n=>(if (i<?maxRes)%nat then
      [if (i<?k)%nat then movRM (resReg i) (tmp (exprContext c) i) else movRI (resReg i) (W 0)]
    else if (i<?k)%nat then [movRM RCX (tmp (exprContext c) i);movMR (slot R15 (tResultOffset (tab c) i)) RCX]
    else [Instruction (Mov64 (Mem (slot R15 (tResultOffset (tab c) i))) (Imm 0))])++loadRes c k (i+1)%nat n end.
Fixpoint zeroVars xs := match xs with
  | []=>[]|x::xs=>Instruction (Mov64 (Mem (slot RSP (8*Z.of_nat x))) (Imm 0))::zeroVars xs end.
Fixpoint storeRes table xs i := match xs with
  | []=>[]|x::xs=>(if (i<?maxRes)%nat then [movMR (slot RSP (8*Z.of_nat x)) (resReg i)]
    else [movRM RCX (slot R15 (tResultOffset table i));movMR (slot RSP (8*Z.of_nat x)) RCX])++storeRes table xs (i+1)%nat end.
Fixpoint compileRegArgs c fr rs es := match rs,es with
  | r::rs,e::es=>valInto c r (without r fr) e++compileRegArgs c (without r fr) rs es|_,_=>[] end.
Fixpoint retVars es xs := match es,xs with
  | [],[]=>true|AguaL.Var y::es,x::xs=>Nat.eqb y x && retVars es xs|_,_=>false end.
Fixpoint nodupNat xs := match xs with
  | []=>true|x::xs=>negb (existsb (Nat.eqb x) xs) && nodupNat xs end.
Definition tailCode c s t := match s,t with
  | AguaL.Call xs f args,AguaL.Return es=>match tailFrame c with
    | Some frame=>if retVars es xs && nodupNat xs && Nat.eqb (List.length xs) (resultCount c) &&
        (resultCount c<=?functionResults c f)%nat && (List.length args<=?List.length argRegs)%nat
      then Some (compileRegArgs c (pool c) argRegs args++burnFuel++
        [Instruction (Bin Add (Reg RSP) (Imm (8*Z.of_nat frame)));Instruction (Jump (functionLabel f))]) else None
    | None=>None end|_,_=>None end.
End AguaLCompileValues.
