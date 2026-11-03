(** The pinned compiler's complete register-stack expression generator.
    The extra context fields are projections of Tab.min64, Tab.tbl64 and
    Ctx.ck. They contain ordinary compile-time data, not semantic contracts.
    Connecting the bounds-analysis computation to these projections and
    proving its soundness are separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin AguaL
  AguaLCompilerLeaf AguaLOperands AguaLCompilerCmp AguaLCompilerDirect
  AguaLCompileExpr AguaLGenPrimitive.
Import ListNotations X64Words X64 X64Parse X64CompilerBin AguaLCompilerLeaf
  AguaLOperands AguaLCompilerCmp AguaLCompilerDirect AguaLCompileExpr AguaLGenPrimitive.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLGen.
Record context := Context {
  core : AguaLCompileExpr.context;
  minimumWords : AguaL.tiered -> nat;
  tableWords : AguaL.tiered -> option nat;
  checkByte : nat -> AguaL.expr -> bool;
  checkWord : AguaL.tiered -> AguaL.expr -> nat -> bool;
  checkTier : nat -> AguaL.expr -> AguaL.expr -> nat -> bool;
  checkPacked : nat -> AguaL.expr -> AguaL.expr -> nat -> bool;
  checkRom : AguaL.expr -> nat -> bool
}.
Definition minimumTier c a := Nat.min (minimumWords c (AguaL.tier0 a)) (minimumWords c (AguaL.Tiered a true)).
Definition regEq a b := if reg_eq_dec a b then true else false.
Definition containsReg r rs := existsb (regEq r) rs.
Definition regOf ctx e := match e with AguaL.Var x=>alloc ctx x | _=>None end.
Definition comm op := match op with BAdd|BMul|BAnd|BOr|BXor=>true | _=>false end.
Definition GenF := reg -> list reg -> option (list directive).
Definition obind {A B} (x : option A) (f : A -> option B) := match x with Some a=>f a|None=>None end.
Definition genLea ctx op a b dst := match op,regOf ctx a,b with
  | BAdd,Some r,AguaL.Const k=>if fitsImm32 k then Some [Instruction (Lea dst (slot r (S k)))] else None
  | BSub,Some r,AguaL.Const k=>let nk:=sub (W 0) k in
      if fitsImm32 nk then Some [Instruction (Lea dst (slot r (S nk)))] else None
  | BAdd,Some r,AguaL.Var y=>option_map (fun s=>[Instruction (Lea dst (Addr r (Some (s,Sc1)) 0))]) (alloc ctx y)
  | _,_,_=>None end.
Definition genAlu ctx op a b (ga gb : GenF) dst fr :=
  match genLea ctx op a b dst with
  | Some code=>Some code
  | None=>match simpleOp (leafContext ctx) b with
    | Some ob=>obind (ga dst fr) (fun ca=>option_map (fun i=>ca++[Instruction i]) (aluOp op dst ob))
    | None=>match (if comm op then simpleOp (leafContext ctx) a else None) with
      | Some oa=>obind (gb dst fr) (fun cb=>option_map (fun i=>cb++[Instruction i]) (aluOp op dst oa))
      | None=>match fr with
        | t::fr'=>obind (ga dst fr) (fun ca=>obind (gb t fr') (fun cb=>
          option_map (fun i=>ca++cb++[Instruction i]) (aluOp op dst (RM (Reg t)))))
        | []=>None end end end end.
Definition genMulhi (ga gb : GenF) dst fr :=
  if (regEq dst RAX || containsReg RAX fr) && containsReg RDX fr then
    match filter (fun r=>negb (regEq r RAX) && negb (regEq r RDX)) (dst::fr) with
    | t::_=>obind (ga RAX (filter (fun r=>negb (regEq r RAX)) (dst::fr))) (fun ca=>
      option_map (fun cb=>ca++cb++[Instruction (Mul (Reg t));movRR dst RDX])
        (gb t (filter (fun r=>negb (regEq r RAX) && negb (regEq r t)) (dst::fr))))
    | []=>None end
  else None.
Definition genBin ctx op a b (ga gb : GenF) dst fr := match op,b with
  | BShl,AguaL.Const k=>option_map (fun ca=>ca++[Instruction (shiftTo true dst (U k mod 64))]) (ga dst fr)
  | BShr,AguaL.Const k=>option_map (fun ca=>ca++[Instruction (shiftTo false dst (U k mod 64))]) (ga dst fr)
  | BMul,AguaL.Const k=>if Z.eqb (U k) (2^Z.log2 (U k)) then
      option_map (fun ca=>ca++[Instruction (shiftTo true dst (Z.log2 (U k)))]) (ga dst fr)
    else genAlu ctx BMul a b ga gb dst fr
  | BMulHi,_=>genMulhi ga gb dst fr
  | BShl,_ | BShr,_=>None
  | _,_=>genAlu ctx op a b ga gb dst fr end.
Definition checkReg (ck : bool) r ln := if ck then chkR r ln else [].
Definition checkImm (ck : bool) r n := if ck then
  [Instruction (Cmp (Reg r) (Imm (Z.of_nat n)));jcc CAE "ca_error"%string] else [].
Definition ldA (isByte : bool) dst a := if isByte then Instruction (MovZX8 dst a) else movRM dst a.
Definition mbx b i (isByte : bool) := Addr b (Some (i,if isByte then Sc1 else Sc8)) 0.
Definition genLd ctx ln bs (isByte : bool) mn (ck : bool) i (gi : GenF) dst fr := match i with
  | AguaL.Const k=>if U k <? 2^28 then
      let loadCode:=[movRM dst bs;ldA isByte dst (slot dst (if isByte then U k else 8*U k))] in
      if (U k <? Z.of_nat mn) || negb ck then Some loadCode else
        Some ([Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++loadCode)
    else None
  | _=>match regOf ctx i with
    | Some r=>Some (checkReg ck r ln++[movRM dst bs;ldA isByte dst (mbx dst r isByte)])
    | None=>match fr with t::_=>option_map (fun ci=>ci++checkReg ck dst ln++
        [movRM t bs;ldA isByte dst (mbx t dst isByte)]) (gi dst fr)
      | []=>None end end end.
Definition genLdT ctx ln c mn (ck : bool) i (gi : GenF) dst fr := match i with
  | AguaL.Const k=>if Z.of_nat c+8*U k <? 2^31 then
      let loadCode:=[movRM dst (slot R15 (Z.of_nat c+8*U k))] in
      if (U k <? Z.of_nat mn) || negb ck then Some loadCode else
        Some ([Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++loadCode)
    else None
  | _=>if Z.of_nat c <? 2^31 then match regOf ctx i with
    | Some r=>Some (checkReg ck r ln++[movRM dst (tdesc r (Z.of_nat c))])
    | None=>option_map (fun ci=>ci++checkReg ck dst ln++[movRM dst (tdesc dst (Z.of_nat c))]) (gi dst fr)
    end else None end.
Definition read32Code ck x t dst ln bs := checkReg ck x ln++
  [movRM t bs;Instruction (Mov32 (Reg dst) (Mem (Addr t (Some (x,Sc4)) 0)))].
Definition readHalfCode ck x t dst ln bs (high : bool) := checkReg ck x ln++
  [movRM t bs;Instruction (Mov32 (Reg dst) (Mem (Addr t (Some (x,Sc8)) (if high then 4 else 0))))].
Definition genLd32h ctx ln bs high ck i (gi : GenF) dst fr := match fr with
  | t::_=>match regOf ctx i with
    | Some r=>Some (readHalfCode ck r t dst ln bs high)
    | None=>option_map (fun ci=>ci++readHalfCode ck dst t dst ln bs high) (gi dst fr) end
  | []=>None end.
Definition genLd32 ctx ln bs ck i (gi : GenF) dst fr := match fr with
  | t::_=>match regOf ctx i with
    | Some r=>Some (read32Code ck r t dst ln bs)
    | None=>option_map (fun ci=>ci++read32Code ck dst t dst ln bs) (gi dst fr) end
  | []=>None end.
Definition genCmp ctx op a b (ga gb : GenF) fr := match cmpIn ctx op a b with
  | Some (cc,i)=>Some (cc,[i])
  | None=>match fr with
    | t::fr'=>match simpleOp (leafContext ctx) b with
      | Some ob=>option_map (fun ca=>(cmpCC op,ca++[Instruction (Cmp (Reg t) ob)])) (ga t fr')
      | None=>match simpleOp (leafContext ctx) a with
        | Some oa=>option_map (fun cb=>(swapCC op,cb++[Instruction (Cmp (Reg t) oa)])) (gb t fr')
        | None=>match fr' with
          | u::fr''=>obind (ga t fr') (fun ca=>option_map
              (fun cb=>(cmpCC op,ca++cb++[Instruction (Cmp (Reg t) (RM (Reg u)))])) (gb u fr''))
          | []=>None end end end
    | []=>None end end.
Fixpoint gen c e dst fr : option (list directive) := let ctx:=core c in match e with
  | AguaL.Const _ | AguaL.Var _ | AguaL.Glob _ | AguaL.Len8 _ | AguaL.Len64 _=>loadInto (leafContext ctx) dst e
  | AguaL.Binary op a b=>genBin ctx op a b (gen c a) (gen c b) dst fr
  | AguaL.Ld8 a i=>genLd ctx (slot R15 (bytesLength ctx a)) (slot R15 (bytesBase ctx a)) true 0
      (checkByte c a i) i (gen c i) dst fr
  | AguaL.Ld64 a i=>let a:=AguaL.tier0 a in match tableWords c a with
    | Some off=>genLdT ctx (slot R15 (wordsLength ctx a)) off (minimumWords c a)
        (checkWord c a i (minimumWords c a)) i (gen c i) dst fr
    | None=>genLd ctx (slot R15 (wordsLength ctx a)) (slot R15 (wordsBase ctx a)) false (minimumWords c a)
        (checkWord c a i (minimumWords c a)) i (gen c i) dst fr end
  | AguaL.Ld64T a t i=>if isT ctx t then
      genLd ctx (tdesc RSI (wordsLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a))) false
        (minimumTier c a) (checkTier c a t i (minimumTier c a)) i (gen c i) dst fr
    else match fr with
      | s::fr'=>obind (gen c t s fr') (fun ct=>option_map (fun code=>ct++tierDesc s++code)
          (genLd ctx (tdesc s (wordsLength ctx (AguaL.tier0 a))) (tdesc s (wordsBase ctx (AguaL.tier0 a))) false
          (minimumTier c a) (checkTier c a t i (minimumTier c a)) i (gen c i) dst fr'))
      | []=>None end
  | AguaL.Len64T a t=>if isT ctx t then Some [movRM dst (tdesc RSI (wordsLength ctx (AguaL.tier0 a)))]
    else option_map (fun ct=>ct++tierDesc dst++[movRM dst (tdesc dst (wordsLength ctx (AguaL.tier0 a)))]) (gen c t dst fr)
  | AguaL.Ldc xs i=>option_map (fun ci=>ci++checkImm (checkRom c i (List.length xs)) dst (List.length xs)++
      [Instruction (MovZX8 dst (Addr R15 (Some (dst,Sc1)) (romOffset ctx xs)))]) (gen c i dst fr)
  | AguaL.CmpW op a b=>match fr with
    | t::_=>option_map (fun '(cc,code)=>code++[movRI dst (W 0);movRI t (W 1);Instruction (Cmov cc dst (Reg t))])
        (genCmp ctx op a b (gen c a) (gen c b) (dst::fr))
    | []=>None end
  | AguaL.Ld8x8 _ _=>None
  | AguaL.Ld32T a t i=>if isT ctx t then
      genLd32 ctx (tdesc RSI (halvesLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a)))
        (checkPacked c a t i (2*minimumTier c a)%nat) i (gen c i) dst fr
    else match t with
      | AguaL.Const u=>genLd32 ctx (slot R15 (halvesLength ctx (AguaL.tierA a u)))
          (slot R15 (wordsBase ctx (AguaL.tierA a u)))
          (checkPacked c a t i (2*minimumWords c (AguaL.tierA a u))%nat) i (gen c i) dst fr
      | _=>match fr with
        | s::fr'=>obind (gen c t s fr') (fun ct=>option_map (fun code=>ct++tierDesc s++code)
            (genLd32 ctx (tdesc s (halvesLength ctx (AguaL.tier0 a))) (tdesc s (wordsBase ctx (AguaL.tier0 a)))
              (checkPacked c a t i (2*minimumTier c a)%nat) i (gen c i) dst fr'))
        | []=>None end end
  | AguaL.Ld32H a t i high=>if isT ctx t then
      genLd32h ctx (tdesc RSI (wordsLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a))) high
        (checkTier c a t i (minimumTier c a)) i (gen c i) dst fr
    else match fr with
      | s::fr'=>obind (gen c t s fr') (fun ct=>option_map (fun code=>ct++tierDesc s++code)
          (genLd32h ctx (tdesc s (wordsLength ctx (AguaL.tier0 a))) (tdesc s (wordsBase ctx (AguaL.tier0 a))) high
            (checkTier c a t i (minimumTier c a)) i (gen c i) dst fr'))
      | []=>None end end.
End AguaLGen.
