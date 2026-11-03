(** Exact optimized assignment and word-store selectors used by compileS.
    These retain upstream operand ordering, immediates, table-relative
    addressing, bounds checks, and conservative fallback decisions. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompilerDirect AguaLGenPrimitive AguaLCompileExpr AguaLGen AguaLCompileContext AguaLCompileValues.
Import ListNotations X64Words X64 X64Parse X64CompilerBin AguaLCompilerLeaf AguaLOperands
  AguaLCompilerDirect AguaLGenPrimitive AguaLCompileExpr AguaLGen AguaLCompileContext AguaLCompileValues.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileStores.
Definition setInPlace c x e := match e with
  | AguaL.Binary op (AguaL.Var y) (AguaL.Const k)=>if Nat.eqb y x && fitsImm32 k then
      option_map Instruction (aluDirect op (match lookupAlloc x (allocation c) with Some r=>Reg r|None=>Mem (slot RSP (8*Z.of_nat x)) end) (Imm (S k)))
    else None|_=>None end.
Definition genStV c e fr : option (list directive*operand*list reg) :=
  match (match simpleOp (leafContext (exprContext c)) e with
    | Some (Imm k)=>Some (Imm k)|Some (RM (Reg r))=>Some (RM (Reg r))|_=>None end) with
  | Some o=>Some ([],o,fr)
  | None=>match fr with v::fr'=>option_map (fun code=>(code,RM (Reg v),fr')) (gen (genContext c) e v fr')|[]=>None end end.
Definition genSt c ln bs mn (ck : bool) i e fr :=
  obind (genStV c e fr) (fun '(cv,src,fr1)=>match i with
  | AguaL.Const k=>if U k <? 2^28 then match fr1 with
      | t::_=>let body:=[movRM t bs;Instruction (Mov64 (Mem (slot t (8*U k))) src)] in
        if (U k <? Z.of_nat mn) || negb ck then Some (cv++body)
        else Some (cv++[Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++body)
      | []=>None end else None
  | _=>match regOf (exprContext c) i with
    | Some r=>match fr1 with
      | t::_=>Some (cv++checkReg ck r ln++[movRM t bs;Instruction (Mov64 (Mem (Addr t (Some (r,Sc8)) 0)) src)])
      | []=>None end
    | None=>match fr1 with
      | x::t::fr2=>option_map (fun ci=>cv++ci++checkReg ck x ln++
          [movRM t bs;Instruction (Mov64 (Mem (Addr t (Some (x,Sc8)) 0)) src)]) (gen (genContext c) i x (t::fr2))
      | _=>None end end end).
Definition genStT c ln off mn (ck : bool) i e fr :=
  obind (genStV c e fr) (fun '(cv,src,fr1)=>match i with
  | AguaL.Const k=>if Z.of_nat off+8*U k <? 2^31 then
      let body:=[Instruction (Mov64 (Mem (slot R15 (Z.of_nat off+8*U k))) src)] in
      if (U k <? Z.of_nat mn) || negb ck then Some (cv++body)
      else Some (cv++[Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++body)
    else None
  | _=>if Z.of_nat off <? 2^31 then match regOf (exprContext c) i with
    | Some r=>Some (cv++checkReg ck r ln++[Instruction (Mov64 (Mem (tdesc r (Z.of_nat off))) src)])
    | None=>match fr1 with
      | x::fr2=>option_map (fun ci=>cv++ci++checkReg ck x ln++[Instruction (Mov64 (Mem (tdesc x (Z.of_nat off))) src)])
          (gen (genContext c) i x fr2)
      | []=>None end end else None end).
Definition genSt64 c a i e := let a:=AguaL.tier0 a in
  let ln:=slot R15 (tWordLength (tab c) a) in let mn:=tMinimum (tab c) a in
  let ck:=checkWord (genContext c) a i mn in match tRelative (tab c) a with
    | Some off=>genStT c ln off mn ck i e (pool c)
    | None=>genSt c ln (slot R15 (tWordBase (tab c) a)) mn ck i e (pool c) end.
Definition genInPlace c x e := match e with
  | AguaL.Binary op (AguaL.Var y) b=>if negb (Nat.eqb y x) then None else
    match lookupAlloc x (allocation c) with
    | Some r=>match op,b with
      | BShl,AguaL.Const k=>Some [Instruction (Shift Shl (Reg r) (CImm (U k mod 64)))]
      | BShr,AguaL.Const k=>Some [Instruction (Shift Shr (Reg r) (CImm (U k mod 64)))]
      | BShl,_|BShr,_|BMulHi,_=>None
      | _,_=>match simpleOp (leafContext (exprContext c)) b with
        | Some ob=>option_map (fun instr=>[Instruction instr]) (aluOp op r ob)
        | None=>match pool c with
          | t::fr=>obind (gen (genContext c) b t fr) (fun cb=>option_map (fun instr=>cb++[Instruction instr]) (aluOp op r (RM (Reg t))))
          | []=>None end end end
    | None=>match simpleOp (leafContext (exprContext c)) b with
      | Some (Imm k)=>option_map (fun instr=>[Instruction instr]) (aluDirect op (Mem (slot RSP (8*Z.of_nat x))) (Imm k))
      | Some (RM (Reg s))=>option_map (fun instr=>[Instruction instr]) (aluDirect op (Mem (slot RSP (8*Z.of_nat x))) (RM (Reg s)))
      | _=>match pool c with
        | t::fr=>obind (gen (genContext c) b t fr) (fun cb=>option_map (fun instr=>cb++[Instruction instr])
            (aluDirect op (Mem (slot RSP (8*Z.of_nat x))) (RM (Reg t))))
        | []=>None end end end
  | _=>None end.
Definition genSet c x e := match genInPlace c x e with
  | Some code=>Some code|None=>match lookupAlloc x (allocation c) with
    | Some r=>genInto c r (pool c) e
    | None=>match simpleOp (leafContext (exprContext c)) e with
      | Some (Imm k)=>Some [Instruction (Mov64 (Mem (slot RSP (8*Z.of_nat x))) (Imm k))]
      | _=>option_map (fun code=>code++[movMR (slot RSP (8*Z.of_nat x)) RAX])
          (gen (genContext c) e RAX (without RAX (pool c))) end end end.
End AguaLCompileStores.
