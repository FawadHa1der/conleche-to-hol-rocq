(** Exact exit-to-assignment conversion used by the upstream leaf inliner. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInlineShift.
Import ListNotations X64Words AguaL AguaLInlineShift.
Open Scope nat_scope.
Module AguaLInlineConvert.
Fixpoint safeExpr e := match e with
| Const _|Var _|Len8 _|Len64 _|Glob _=>true
| Binary _ a b|CmpW _ a b=>safeExpr a && safeExpr b|_=>false end.
Fixpoint retAssign xs es := match xs,es with
| [],es=>if forallb safeExpr es then Some Skip else None
| x::xs,[]=>option_map (Seq (Assign x (Const (W 0%Z)))) (retAssign xs [])
| x::xs,e::es=>option_map (Seq (Assign x e)) (retAssign xs es) end.
Fixpoint allExit s := match s with
| Return _|Stop _|Break=>true|Seq s t=>allExit s || allExit t|Ite _ s t=>allExit s && allExit t|_=>false end.
Fixpoint convert o xs s k := match s with
| Skip=>Some (Seq Skip k)|Assign x e=>Some (Seq (Assign (x+o) (shiftExpr o e)) k)
| St8 a i e=>Some (Seq (St8 a (shiftExpr o i) (shiftExpr o e)) k)
| St64 a i e=>Some (Seq (St64 a (shiftExpr o i) (shiftExpr o e)) k)
| Seq a b=>optionBind (convert o xs b k) (convert o xs a)
| Ite c s t=>if allExit s then optionBind (convert o xs s Skip) (fun s=>option_map (Ite (shiftCond o c) s) (convert o xs t k))
  else if allExit t then optionBind (convert o xs s k) (fun s=>option_map (Ite (shiftCond o c) s) (convert o xs t Skip))
  else option_map (fun s=>Seq s k) (shiftStmt o false (Ite c s t))
| While c s=>option_map (fun s=>Seq (While (shiftCond o c) s) k) (shiftStmt o true s)
| Break=>retAssign xs []|Return es=>retAssign xs (map (shiftExpr o) es)|Call _ _ _=>None
| Stop e=>Some (Stop (shiftExpr o e))|GSet g e=>Some (Seq (GSet g (shiftExpr o e)) k)
| St64T a t i e=>Some (Seq (St64T a (shiftExpr o t) (shiftExpr o i) (shiftExpr o e)) k)
| Copy64 d di a si n=>Some (Seq (Copy64 (shiftWarr o d) (shiftExpr o di) (shiftWarr o a) (shiftExpr o si) (shiftExpr o n)) k)
| Copy8W d di a si n=>Some (Seq (Copy8W (shiftWarr o d) (shiftExpr o di) a (shiftExpr o si) (shiftExpr o n)) k)
| Scan8 x a i e c=>Some (Seq (Scan8 (x+o) a (shiftExpr o i) (shiftExpr o e) c) k)
| St32T a t i e=>Some (Seq (St32T a (shiftExpr o t) (shiftExpr o i) (shiftExpr o e)) k) end.
Fixpoint zeroStmt o xs := match xs with []=>Skip|x::xs=>Seq (Assign (x+o) (Const (W 0%Z))) (zeroStmt o xs) end.
Fixpoint paramStmt o i es := match es with []=>Skip|e::es=>Seq (Assign (i+o) e) (paramStmt o (i+1) es) end.
Theorem safe_expr_succeeds e s : safeExpr e=true -> exists v,evalE e s=Ok v.
Proof.
  induction e; cbn [safeExpr evalE]; intro Safe; try discriminate; try (eexists; reflexivity).
  - apply andb_true_iff in Safe as [A B]; destruct (IHe1 A) as [x X],(IHe2 B) as [y Y]; rewrite X,Y; eexists; reflexivity.
  - apply andb_true_iff in Safe as [A B]; destruct (IHe1 A) as [x X],(IHe2 B) as [y Y]; rewrite X,Y; eexists; reflexivity.
Qed.
Theorem safe_args_succeed es s : forallb safeExpr es=true -> exists vs,evalArgs es s=Ok vs.
Proof.
  induction es as [|e es IH]; [intros; exists []; reflexivity|].
  cbn [forallb]; rewrite andb_true_iff; intros [Safe Rest].
  destruct (safe_expr_succeeds e s Safe) as [v V],(IH Rest) as [vs VS].
  cbn [evalArgs]; rewrite V,VS; eexists; reflexivity.
Qed.
Print Assumptions safe_expr_succeeds.
End AguaLInlineConvert.
