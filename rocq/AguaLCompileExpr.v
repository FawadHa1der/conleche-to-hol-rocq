(** Complete compileE definition at the pinned upstream revision. This module
    ports every expression constructor and optimization selector. Its context
    is the projection of Ctx/Tab read by compileE; table-layout validity and the
    structural simulation are separate proof obligations, not record fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin AguaL
  AguaLCompilerLeaf AguaLOperands AguaLCompilerCmp AguaLCompilerBool
  AguaLCompilerSimple AguaLCompilerCompose AguaLTemps.
Import ListNotations X64Words X64 X64Parse X64CompilerBin AguaLCompilerLeaf
  AguaLOperands AguaLCompilerCmp AguaLCompilerBool AguaLCompilerSimple
  AguaLCompilerCompose AguaLTemps.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileExpr.
Record context := Context {
  alloc : nat -> option reg;
  localCount : nat;
  tierLocal : option nat;
  globOffset : nat -> Z;
  bytesLength : nat -> Z;
  bytesBase : nat -> Z;
  wordsLength : AguaL.tiered -> Z;
  wordsBase : AguaL.tiered -> Z;
  halvesLength : AguaL.tiered -> Z;
  romBase : Z;
  rom : list byte
}.
Definition leafContext ctx := AguaLCompilerLeaf.Context (alloc ctx) (globOffset ctx)
  (bytesLength ctx) (fun a=>wordsLength ctx (AguaL.tier0 a)).
Definition tmp ctx t := slot RSP (tmpOff (localCount ctx) t).
Definition isT ctx e := match e,tierLocal ctx with
  | AguaL.Var x,Some y=>Nat.eqb y x | _,_=>false end.
Definition tdesc r off := Addr R15 (Some (r,Sc8)) off.
Definition movRI r w := Instruction (Mov64 (Reg r) (Imm (S w))).
Definition movRR r s := Instruction (Mov64 (Reg r) (RM (Reg s))).
Definition movRM r a := Instruction (Mov64 (Reg r) (RM (Mem a))).
Definition movMR a r := Instruction (Mov64 (Mem a) (RM (Reg r))).
Definition cmpRM r a := Instruction (Cmp (Reg r) (RM (Mem a))).
Definition jcc c l := Instruction (JumpIf c l).
Definition chkR r a := [cmpRM r a;jcc CAE "ca_error"].
Definition tierDesc r := [Instruction (Bin And (Reg r) (Imm 1))].
Definition ld32Code x t d ln bs := chkR x ln ++
  [movRM t bs;Instruction (Mov32 (Reg d) (Mem (Addr t (Some (x,Sc4)) 0)))].
Definition ld32hCode x t d ln bs (high : bool) := chkR x ln ++
  [movRM t bs;Instruction (Mov32 (Reg d) (Mem (Addr t (Some (x,Sc8)) (if high then 4 else 0))))].
(** Explicit conditional preserves the original Bool.andb equation while
    avoiding eager evaluation of a long ROM suffix after a byte mismatch. *)
Fixpoint bytePrefix (a b : list byte) := match a,b with
  | [],_=>true | _::_,[]=>false
  | x::xs,y::ys=>if Z.eqb (UB x) (UB y) then bytePrefix xs ys else false end.
Fixpoint romIdx d bytes : nat := match bytes with
  | []=>0 | b::bs=>if bytePrefix d (b::bs) then 0 else Datatypes.S (romIdx d bs) end.
Definition romOffset ctx d := romBase ctx+Z.of_nat (romIdx d (rom ctx)).
Definition srcLen ctx r s := match s with
  | AguaL.ArrBytes a=>movRM r (slot R15 (bytesLength ctx a))
  | AguaL.RomBytes d=>movRI r (W (Z.of_nat (List.length d))) end.
Definition srcBase ctx s := match s with
  | AguaL.ArrBytes a=>movRM RCX (slot R15 (bytesBase ctx a))
  | AguaL.RomBytes d=>Instruction (Lea RCX (slot R15 (romOffset ctx d))) end.
Definition swapCC c := match c with
  | AguaL.Eq=>CE | AguaL.Ne=>CNE | AguaL.Ult=>CA | AguaL.Ule=>CAE | AguaL.Slt=>CG | AguaL.Sle=>CGE end.
Definition cmpOk m o := match m,o with Mem _,RM (Mem _)=>false | _,_=>true end.
Definition cmpIn ctx c a b :=
  match simpleOp (leafContext ctx) a,simpleOp (leafContext ctx) b with
  | Some (RM m),Some o=>if cmpOk m o then Some (cmpCC c,Instruction (Cmp m o)) else None
  | Some o,Some (RM m)=>if cmpOk m o then Some (swapCC c,Instruction (Cmp m o)) else None
  | _,_=>None end.
Definition cmpSimple ctx b := match simpleOp (leafContext ctx) b with
  | Some o=>Some [Instruction (Cmp (Reg RAX) o)]
  | None=>option_map (fun code=>code++[Instruction (Cmp (Reg RAX) (RM (Reg RCX)))])
      (loadInto (leafContext ctx) RCX b) end.
Definition materialize cc := [movRI RAX (W 0);movRI RDX (W 1);Instruction (Cmov cc RAX (Reg RDX))].
Definition ldWord ln bs := chkR RAX ln ++
  [movRM RCX bs;movRM RAX (Addr RCX (Some (RAX,Sc8)) 0)].
Definition ldByte ln bs := chkR RAX ln ++
  [movRM RCX bs;Instruction (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0))].

Fixpoint compileE ctx e (k : nat) : list directive := match e with
  | AguaL.Const w=>[movRI RAX w]
  | AguaL.Var x=>[match alloc ctx x with Some r=>movRR RAX r | None=>movRM RAX (slot RSP (8*Z.of_nat x)) end]
  | AguaL.Binary op a b=>match binSimple (leafContext ctx) op b with
    | Some code=>compileE ctx a k++code
    | None=>fallbackBin (compileE ctx a k) (compileE ctx b (k+1)) op (tmpOff (localCount ctx) k) end
  | AguaL.Ld8 a i=>compileE ctx i k++ldByte (slot R15 (bytesLength ctx a)) (slot R15 (bytesBase ctx a))
  | AguaL.Ld64 a i=>compileE ctx i k++ldWord (slot R15 (wordsLength ctx (AguaL.tier0 a))) (slot R15 (wordsBase ctx (AguaL.tier0 a)))
  | AguaL.Len8 a=>[movRM RAX (slot R15 (bytesLength ctx a))]
  | AguaL.Len64 a=>[movRM RAX (slot R15 (wordsLength ctx (AguaL.tier0 a)))]
  | AguaL.CmpW c a b=>match cmpIn ctx c a b with
    | Some (cc,d)=>d::materialize cc
    | None=>match cmpSimple ctx b with
      | Some code=>compileE ctx a k++code++materialize (cmpCC c)
      | None=>compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++
        [movRR RCX RAX;movRM RAX (tmp ctx k);Instruction (Cmp (Reg RAX) (RM (Reg RCX)))]++materialize (cmpCC c) end end
  | AguaL.Ldc d i=>compileE ctx i k++
    [Instruction (Cmp (Reg RAX) (Imm (Z.of_nat (List.length d))));jcc CAE "ca_error";
     Instruction (Lea RCX (slot R15 (romOffset ctx d)));
     Instruction (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0))]
  | AguaL.Glob g=>[movRM RAX (slot R15 (globOffset ctx g))]
  | AguaL.Ld64T a t i=>
    if isT ctx t then compileE ctx i k++ldWord (tdesc RSI (wordsLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a)))
    else (match loadInto (leafContext ctx) RDX t with
      | Some ld=>compileE ctx i k++ld
      | None=>compileE ctx t k++[movMR (tmp ctx k) RAX]++compileE ctx i (k+1)++[movRM RDX (tmp ctx k)] end)++
      tierDesc RDX++ldWord (tdesc RDX (wordsLength ctx (AguaL.tier0 a))) (tdesc RDX (wordsBase ctx (AguaL.tier0 a)))
  | AguaL.Len64T a t=>if isT ctx t then [movRM RAX (tdesc RSI (wordsLength ctx (AguaL.tier0 a)))]
    else compileE ctx t k++tierDesc RAX++[movRM RAX (tdesc RAX (wordsLength ctx (AguaL.tier0 a)))]
  | AguaL.Ld8x8 s i=>compileE ctx i k++
    [srcLen ctx RDX s;Instruction (Cmp (Reg RDX) (Imm 8));jcc CB "ca_error";
     Instruction (Bin Sub (Reg RDX) (Imm 8));Instruction (Cmp (Reg RAX) (RM (Reg RDX)));jcc CA "ca_error";
     srcBase ctx s;movRM RAX (Addr RCX (Some (RAX,Sc1)) 0)]
  | AguaL.Ld32T a t i=>
    if isT ctx t then compileE ctx i k++ld32Code RAX RCX RAX (tdesc RSI (halvesLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a)))
    else match t with
    | AguaL.Const c=>compileE ctx i k++ld32Code RAX RCX RAX (slot R15 (halvesLength ctx (AguaL.tierA a c))) (slot R15 (wordsBase ctx (AguaL.tierA a c)))
    | _=>(match loadInto (leafContext ctx) RDX t with
      | Some ld=>compileE ctx i k++ld
      | None=>compileE ctx t k++[movMR (tmp ctx k) RAX]++compileE ctx i (k+1)++[movRM RDX (tmp ctx k)] end)++
      tierDesc RDX++ld32Code RAX RCX RAX (tdesc RDX (halvesLength ctx (AguaL.tier0 a))) (tdesc RDX (wordsBase ctx (AguaL.tier0 a))) end
  | AguaL.Ld32H a t i high=>
    if isT ctx t then compileE ctx i k++ld32hCode RAX RCX RAX (tdesc RSI (wordsLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a))) high
    else (match loadInto (leafContext ctx) RDX t with
      | Some ld=>compileE ctx i k++ld
      | None=>compileE ctx t k++[movMR (tmp ctx k) RAX]++compileE ctx i (k+1)++[movRM RDX (tmp ctx k)] end)++
      tierDesc RDX++ld32hCode RAX RCX RAX (tdesc RDX (wordsLength ctx (AguaL.tier0 a))) (tdesc RDX (wordsBase ctx (AguaL.tier0 a))) high
  end.
End AguaLCompileExpr.
