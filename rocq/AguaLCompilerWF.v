(** Exact executable specifications of pinned Compiler/WF.lean. Rocq checks
    the transparent wfSpec computations; Lean's evaluation-only opaque
    wrapper does not change the predicate. Table membership is derived
    through the full checked descriptor table, not arbitrary predicates. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLTemps AguaLCompileExpr AguaLBulkOperands AguaLTable.
Import ListNotations AguaLTemps AguaLCompileExpr AguaLBulkOperands AguaLTable.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLCompilerWF.
Definition maxOff := 2^28.
Definition romContains t bytes := bytePrefix bytes (skipn (romIdx bytes (AguaLTable.rom t)) (AguaLTable.rom t)).
Definition byteSourceWF t s := match s with AguaL.ArrBytes a=>dom8 t a|AguaL.RomBytes bytes=>romContains t bytes && (List.length bytes <? 2^31) end.
Fixpoint exprWF nl t e := match e with
| AguaL.Const _=>true|AguaL.Var x=>x <? nl
| AguaL.Binary _ a b|AguaL.CmpW _ a b=>exprWF nl t a && exprWF nl t b
| AguaL.Ld8 a i=>dom8 t a && exprWF nl t i
| AguaL.Ld64 a i=>dom64 t (AguaL.tier0 a) && exprWF nl t i
| AguaL.Len8 a=>dom8 t a|AguaL.Len64 a=>dom64 t (AguaL.tier0 a)
| AguaL.Ldc bytes i=>romContains t bytes && exprWF nl t i
| AguaL.Glob g=>g <? ng t
| AguaL.Ld64T a tier i|AguaL.Ld32H a tier i _=>dom64 t (tier1 a) && exprWF nl t tier && exprWF nl t i
| AguaL.Len64T a tier=>dom64 t (tier1 a) && exprWF nl t tier
| AguaL.Ld8x8 s i=>byteSourceWF t s && exprWF nl t i
| AguaL.Ld32T a tier i=>tier32Ok t a tier && exprWF nl t tier && exprWF nl t i
end.
Fixpoint condWF nl t c := match c with
| AguaL.Compare _ a b=>exprWF nl t a && exprWF nl t b
| AguaL.CAnd p q|AguaL.COr p q=>condWF nl t p && condWF nl t q|AguaL.CNot p=>condWF nl t p end.
Definition warrWF nl t a := match a with AguaL.Plain a=>dom64 t (AguaL.tier0 a)
| AguaL.Tier a tier=>dom64 t (tier1 a) && isBlockOperand tier && exprWF nl t tier end.
Definition operandWF nl t e := isBlockOperand e && exprWF nl t e.
Fixpoint stmtWF p nl t s := match s with
| AguaL.Skip|AguaL.Break=>true
| AguaL.Stop e=>exprWF nl t e
| AguaL.Assign x e=>(x <? nl) && exprWF nl t e
| AguaL.St8 a i e=>dom8 t a && exprWF nl t i && exprWF nl t e
| AguaL.St64 a i e=>dom64 t (AguaL.tier0 a) && exprWF nl t i && exprWF nl t e
| AguaL.Seq a b=>stmtWF p nl t a && stmtWF p nl t b
| AguaL.Ite c a b=>condWF nl t c && stmtWF p nl t a && stmtWF p nl t b
| AguaL.While c a=>condWF nl t c && stmtWF p nl t a
| AguaL.Return es=>forallb (exprWF nl t) es && (List.length es <=? nres t)
| AguaL.Call xs f args=>forallb (fun x=>x <? nl) xs && (List.length xs <=? nres t) && forallb (exprWF nl t) args &&
  match AguaL.lookup p f with Some fd=>Nat.eqb (List.length args) (AguaL.nparams fd)|None=>false end
| AguaL.GSet g e=>(g <? ng t) && exprWF nl t e
| AguaL.St64T a tier i e=>dom64 t (tier1 a) && isSimple tier && exprWF nl t tier && exprWF nl t i && exprWF nl t e
| AguaL.Copy64 da di sa si n=>warrWF nl t da && operandWF nl t di && warrWF nl t sa && operandWF nl t si && operandWF nl t n
| AguaL.Copy8W da di s si n=>warrWF nl t da && operandWF nl t di && byteSourceWF t s && operandWF nl t si && operandWF nl t n
| AguaL.Scan8 x s i e classes=>(x <? nl) && byteSourceWF t s && operandWF nl t i && operandWF nl t e &&
  Nat.eqb (List.length classes) 256 && romContains t classes
| AguaL.St32T a tier i e=>tier32Ok t a tier && isSimple tier && exprWF nl t tier && exprWF nl t i && exprWF nl t e
end.
Definition functionWF p t fd := (AguaL.nparams fd <=? AguaL.nlocals fd) && stmtWF p (AguaL.nlocals fd) t (AguaL.body fd) &&
  (8*frameWords fd+8 <? maxOff).
Fixpoint namesUnique names := match names with []=>true|x::xs=>negb (existsb (String.eqb x) xs) && namesUnique xs end.
Definition programWF t p := forallb (fun entry=>functionWF p t (snd entry)) p && namesUnique (map fst p) &&
  (16+24*(nb t+nw t)+8*romWords t+8*nxres t+8*ng t <? maxOff).
Lemma operandWF_parts nl t e : operandWF nl t e=true -> isBlockOperand e=true /\ exprWF nl t e=true.
Proof. unfold operandWF; apply andb_true_iff. Qed.
Lemma functionWF_parts p t fd : functionWF p t fd=true -> AguaL.nparams fd<=AguaL.nlocals fd /\
  stmtWF p (AguaL.nlocals fd) t (AguaL.body fd)=true /\ 8*frameWords fd+8<maxOff.
Proof. unfold functionWF; rewrite !andb_true_iff,Nat.leb_le,Nat.ltb_lt; tauto. Qed.
Lemma scanWF_parts p nl t x s i e classes : stmtWF p nl t (AguaL.Scan8 x s i e classes)=true ->
  x<nl /\ byteSourceWF t s=true /\ operandWF nl t i=true /\ operandWF nl t e=true /\ List.length classes=256 /\ romContains t classes=true.
Proof. cbn [stmtWF]; rewrite !andb_true_iff,Nat.ltb_lt,Nat.eqb_eq; tauto. Qed.
Print Assumptions functionWF_parts.
End AguaLCompilerWF.
