(** Data projections of the pinned compiler's full Ctx and Tab used by
    command lowering. Allocation and scratch pools are computed from the
    same finite allocation list. The full table builder, result-count tree,
    and function allocation construction are connected separately. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs AguaLCompilerLeaf AguaL AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLBceConnect.
Import ListNotations X64Words X64 X64Parse X64Proofs AguaLCompilerLeaf AguaLCompileExpr AguaLGen AguaLCompileCond AguaLBce AguaLBceConnect.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileContext.
Record table := Table {
  tGlobal : nat -> Z;
  tByteLength : nat -> Z;
  tByteBase : nat -> Z;
  tWordLength : AguaL.tiered -> Z;
  tWordBase : AguaL.tiered -> Z;
  tHalfLength : AguaL.tiered -> Z;
  tRomBase : Z;
  tRom : list byte;
  tMinimum : AguaL.tiered -> nat;
  tRelative : AguaL.tiered -> option nat;
  tResultOffset : nat -> Z
}.
Record context := Context {
  tab : table;
  functionName : string;
  localsCount : nat;
  breakLabel : string;
  resultCount : nat;
  functionResults : string -> nat;
  leaf : bool;
  allocation : list (nat*reg);
  tailFrame : option nat;
  tierVariable : option nat;
  stackNeed : nat;
  boundsFacts : option AguaLBce.facts
}.
Fixpoint lookupAlloc x (al : list (nat*reg)) :=  match al with []=>None|(y,r)::rest=>if Nat.eqb x y then Some r else lookupAlloc x rest end.
Definition exprContext c := AguaLCompileExpr.Context (fun x=>lookupAlloc x (allocation c)) (localsCount c) (tierVariable c)
  (tGlobal (tab c)) (tByteLength (tab c)) (tByteBase (tab c)) (tWordLength (tab c)) (tWordBase (tab c))
  (tHalfLength (tab c)) (tRomBase (tab c)) (tRom (tab c)).
Definition genContext c := analyzed (exprContext c) (tMinimum (tab c)) (tRelative (tab c)) (boundsFacts c).
Definition pool c := registerPool (allocation c) (tierVariable c).
Definition label c path marker := localLabel (functionName c) path marker.
Definition returnLabel c := label c 0 "R"%string.
Definition endLabel c := label c 0 "Z"%string.
Definition functionLabel f := ("ca_f_"++f)%string.
Definition withFacts c fa := Context (tab c) (functionName c) (localsCount c) (breakLabel c) (resultCount c)
  (functionResults c) (leaf c) (allocation c) (tailFrame c) (tierVariable c) (stackNeed c) fa.
Definition withBreakFacts c brk fa := Context (tab c) (functionName c) (localsCount c) brk (resultCount c)
  (functionResults c) (leaf c) (allocation c) (tailFrame c) (tierVariable c) (stackNeed c) fa.
Definition rbxFree c := negb (existsb (fun xr=>regEq (snd xr) RBX) (allocation c)).
Definition argRegs := [RDI;R8;R9;R10;R11;RSI].
Definition maxRes := 6%nat.
Definition resReg i := match i with 0%nat=>RAX|1%nat=>RDI|2%nat=>R8|3%nat=>R9|4%nat=>R10|_=>R11 end.
Definition without r rs := filter (fun x=>negb (regEq x r)) rs.
Definition storeRax c x := match lookupAlloc x (allocation c) with
  Some r=>movRR r RAX|None=>movMR (slot RSP (8*Z.of_nat x)) RAX end.
Definition tregSet := [movRR RSI RAX;Instruction (Bin And (Reg RSI) (Imm 1))].
Lemma withFacts_core c fa : exprContext (withFacts c fa)=exprContext c.
Proof. reflexivity. Qed.
Lemma genContext_core c : core (genContext c)=exprContext c.
Proof. reflexivity. Qed.
End AguaLCompileContext.
