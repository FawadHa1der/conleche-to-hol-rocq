(** Exact tier selection and leaf register allocation at the pinned compiler
    revision, including weighted ranking, parameter registers, allocOk, and
    the checked fallback to an empty allocation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64 AguaL AguaLGen AguaLCompileContext AguaLCompileValues AguaLAllocationUses AguaLActualTemps.
Import ListNotations X64 AguaLGen AguaLCompileContext AguaLCompileValues AguaLAllocationUses AguaLActualTemps.
Set Implicit Arguments.
Module AguaLFunctionAllocation.
Definition allocRegisters := [RDI;R8;R9;R10;R11;RSI;RBX;R12;R13].
Definition betterTier uses i best := match best with Some y=>(2<=?nth i uses 0) && (nth y uses 0<=?nth i uses 0)
  | None=>(2<=?nth i uses 0) end.
Fixpoint bestTier uses i best := match i with O=>best|Datatypes.S i=>bestTier uses i (if betterTier uses i best then Some i else best) end.
Definition tierOf fd := if stmtCalls (AguaL.body fd) || (List.length argRegs<=?AguaL.nparams fd) || (AguaL.nlocals fd<?AguaL.nparams fd)
  then None else bestTier (stmtTierUses 1 (repeat 0 (AguaL.nparams fd)) (AguaL.body fd)) (AguaL.nparams fd) None.
Fixpoint rankInsert uses x xs := match xs with
  | []=>[x] | y::ys=>if (nth y uses 0<?nth x uses 0) || ((nth x uses 0=?nth y uses 0) && (x<=?y)) then x::y::ys else y::rankInsert uses x ys end.
Fixpoint rankSort uses xs := match xs with []=>[] | x::xs=>rankInsert uses x (rankSort uses xs) end.
Definition optionNatEq x y := match x,y with Some x,Some y=>Nat.eqb x y|None,None=>true|_,_=>false end.
Definition optionRegEq x y := match x,y with Some x,Some y=>regEq x y|None,None=>true|_,_=>false end.
Definition leafAllocation fd := if stmtCalls (AguaL.body fd) || (List.length argRegs<?AguaL.nparams fd) then [] else
  let uses:=stmtUses 1 (repeat 0 (AguaL.nlocals fd)) (AguaL.body fd) in
  let uses:=fold_left (fun acc i=>modifyCount i 1 acc) (seq 0 (AguaL.nparams fd)) uses in
  let ranked:=rankSort uses (filter (fun x=>0<?nth x uses 0) (seq 0 (AguaL.nlocals fd))) in
  let chosen:=firstn (List.length allocRegisters) (filter (fun y=>negb (optionNatEq (tierOf fd) (Some y))) ranked) in
  let ps:=map (fun i=>(i,nth i argRegs RDI)) (filter (fun x=>x<?AguaL.nparams fd) chosen) in
  let free:=filter (fun r=>containsReg r allocRegisters && negb (existsb (fun xr=>regEq (snd xr) r) ps) &&
    (negb (regEq r RSI) || match tierOf fd with None=>true|Some _=>false end)) [R13;R12;RBX;RSI;R11;R10;R9;R8;RDI] in
  ps++combine (filter (fun x=>AguaL.nparams fd<=?x) chosen) free.
Fixpoint nodupRegs rs := match rs with []=>true|r::rs=>negb (existsb (regEq r) rs) && nodupRegs rs end.
Definition allocOk np al := forallb (fun xr=>containsReg (snd xr) allocRegisters &&
  ((np<=?fst xr) || optionRegEq (nth_error argRegs (fst xr)) (Some (snd xr)))) al &&
  nodupRegs (map (@snd nat reg) al) && nodupNat (map (@fst nat reg) al) &&
  (match al with []=>true|_=>false end || (np<=?List.length argRegs)).
Definition tierFree tier al := match tier with
  | Some x=>(match lookupAlloc x al with None=>true|Some _=>false end) && forallb (fun xr=>negb (regEq (snd xr) RSI)) al
  | None=>true end.
Definition functionAllocation fd := if negb (stmtCalls (AguaL.body fd)) && allocOk (AguaL.nparams fd) (leafAllocation fd) && tierFree (tierOf fd) (leafAllocation fd)
  then leafAllocation fd else [].
Fixpoint statementResults s : nat := match s with
  | AguaL.Return es=>List.length es | AguaL.Seq a b | AguaL.Ite _ a b=>Nat.max (statementResults a) (statementResults b)
  | AguaL.While _ a=>statementResults a | _=>0 end.
Definition functionFrame fd := AguaL.nlocals fd+tempsS (functionAllocation fd) (statementResults (AguaL.body fd)) (AguaL.body fd).
Lemma calling_allocation_empty fd : stmtCalls (AguaL.body fd)=true -> functionAllocation fd=[].
Proof. intro Calls; unfold functionAllocation; rewrite Calls; reflexivity. Qed.
Lemma calling_tier_none fd : stmtCalls (AguaL.body fd)=true -> tierOf fd=None.
Proof. intro Calls; unfold tierOf; rewrite Calls; reflexivity. Qed.
Print Assumptions calling_allocation_empty.
End AguaLFunctionAllocation.
