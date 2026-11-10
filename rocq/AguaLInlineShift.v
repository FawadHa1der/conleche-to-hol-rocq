(** Exact local renaming from Compiler/Inline.lean and its expression
    semantics. The checked compiler target is the inlined program; these
    components begin the separate refinement back to the original program. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL.
Import ListNotations AguaL.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineShift.
Fixpoint shiftExpr o e := match e with
| Const w=>Const w|Var x=>Var (x+o)
| Binary op a b=>Binary op (shiftExpr o a) (shiftExpr o b)
| Ld8 a i=>Ld8 a (shiftExpr o i)|Ld64 a i=>Ld64 a (shiftExpr o i)
| Len8 a=>Len8 a|Len64 a=>Len64 a
| CmpW c a b=>CmpW c (shiftExpr o a) (shiftExpr o b)
| Ldc d i=>Ldc d (shiftExpr o i)|Glob g=>Glob g
| Ld64T a t i=>Ld64T a (shiftExpr o t) (shiftExpr o i)
| Len64T a t=>Len64T a (shiftExpr o t)
| Ld8x8 s i=>Ld8x8 s (shiftExpr o i)
| Ld32T a t i=>Ld32T a (shiftExpr o t) (shiftExpr o i)
| Ld32H a t i hi=>Ld32H a (shiftExpr o t) (shiftExpr o i) hi end.
Definition shiftWarr o a := match a with Plain a=>Plain a|Tier a t=>Tier a (shiftExpr o t) end.
Fixpoint shiftCond o c := match c with
| Compare c a b=>Compare c (shiftExpr o a) (shiftExpr o b)
| CAnd p q=>CAnd (shiftCond o p) (shiftCond o q)
| COr p q=>COr (shiftCond o p) (shiftCond o q)|CNot p=>CNot (shiftCond o p) end.
Definition optionBind {A B} (a:option A) (f:A->option B) := match a with Some x=>f x|None=>None end.
Fixpoint shiftStmt o inLoop s := match s with
| Skip=>Some Skip|Assign x e=>Some (Assign (x+o) (shiftExpr o e))
| St8 a i e=>Some (St8 a (shiftExpr o i) (shiftExpr o e))
| St64 a i e=>Some (St64 a (shiftExpr o i) (shiftExpr o e))
| Seq s t=>optionBind (shiftStmt o inLoop s) (fun s=>option_map (Seq s) (shiftStmt o inLoop t))
| Ite c s t=>optionBind (shiftStmt o inLoop s) (fun s=>option_map (Ite (shiftCond o c) s) (shiftStmt o inLoop t))
| While c s=>option_map (While (shiftCond o c)) (shiftStmt o true s)
| Break=>if inLoop then Some Break else None|Return _|Call _ _ _=>None
| Stop e=>Some (Stop (shiftExpr o e))|GSet g e=>Some (GSet g (shiftExpr o e))
| St64T a t i e=>Some (St64T a (shiftExpr o t) (shiftExpr o i) (shiftExpr o e))
| Copy64 d di a si n=>Some (Copy64 (shiftWarr o d) (shiftExpr o di) (shiftWarr o a) (shiftExpr o si) (shiftExpr o n))
| Copy8W d di a si n=>Some (Copy8W (shiftWarr o d) (shiftExpr o di) a (shiftExpr o si) (shiftExpr o n))
| Scan8 x a i e c=>Some (Scan8 (x+o) a (shiftExpr o i) (shiftExpr o e) c)
| St32T a t i e=>Some (St32T a (shiftExpr o t) (shiftExpr o i) (shiftExpr o e)) end.
Definition Shifted o s t := heap t=heap s /\ forall x,locals t (x+o)=locals s x.
Theorem shift_expr_correct e o s t : Shifted o s t -> evalE (shiftExpr o e) t=evalE e s.
Proof.
  intros [Heap Loc]; induction e; cbn [shiftExpr evalE]; rewrite ?IHe,?IHe1,?IHe2,?Heap,?Loc; reflexivity.
Qed.
Theorem shift_cond_correct c o s t : Shifted o s t -> evalC (shiftCond o c) t=evalC c s.
Proof.
  intro Rel; induction c; cbn [shiftCond evalC]; rewrite ?IHc,?IHc1,?IHc2,?(@shift_expr_correct _ _ _ _ Rel); reflexivity.
Qed.
Theorem shift_warr_correct a o s t : Shifted o s t -> evalWarr (shiftWarr o a) t=evalWarr a s.
Proof. intro Rel; destruct a; cbn [shiftWarr evalWarr]; [reflexivity|rewrite (shift_expr_correct _ Rel); reflexivity]. Qed.
Print Assumptions shift_expr_correct.
End AguaLInlineShift.
