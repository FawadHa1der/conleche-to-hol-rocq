(** Exact variable bounds used to place an inlined callee above every
    caller local; the caller expressions are insensitive to higher locals. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL.
Import ListNotations AguaL.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineBounds.
Fixpoint exprBound e := match e with
| Var x=>x+1
| Binary _ a b|CmpW _ a b|Ld64T _ a b|Ld32T _ a b|Ld32H _ a b _=>Nat.max (exprBound a) (exprBound b)
| Ld8 _ i|Ld64 _ i|Ldc _ i|Len64T _ i|Ld8x8 _ i=>exprBound i|_=>0 end.
Definition warrBound a := match a with Plain _=>0|Tier _ t=>exprBound t end.
Fixpoint condBound c := match c with
| Compare _ a b=>Nat.max (exprBound a) (exprBound b)
| CAnd p q|COr p q=>Nat.max (condBound p) (condBound q)|CNot p=>condBound p end.
Fixpoint argsBound es := match es with []=>0|e::es=>Nat.max (exprBound e) (argsBound es) end.
Fixpoint varsBound xs := match xs with []=>0|x::xs=>Nat.max (x+1) (varsBound xs) end.
Fixpoint stmtBound s := match s with
| Skip|Break=>0|Assign x e=>Nat.max (x+1) (exprBound e)
| St8 _ i e|St64 _ i e=>Nat.max (exprBound i) (exprBound e)
| Seq s t=>Nat.max (stmtBound s) (stmtBound t)
| Ite c s t=>Nat.max (condBound c) (Nat.max (stmtBound s) (stmtBound t))
| While c s=>Nat.max (condBound c) (stmtBound s)
| Return es=>argsBound es|Call xs _ args=>Nat.max (varsBound xs) (argsBound args)
| Stop e|GSet _ e=>exprBound e
| St64T _ t i e|St32T _ t i e=>Nat.max (exprBound t) (Nat.max (exprBound i) (exprBound e))
| Copy64 d di a si n=>Nat.max (warrBound d) (Nat.max (exprBound di) (Nat.max (warrBound a) (Nat.max (exprBound si) (exprBound n))))
| Copy8W d di _ si n=>Nat.max (warrBound d) (Nat.max (exprBound di) (Nat.max (exprBound si) (exprBound n)))
| Scan8 x _ i e _=>Nat.max (x+1) (Nat.max (exprBound i) (exprBound e)) end.
Definition Below o s t := heap t=heap s /\ forall x,x<o -> locals t x=locals s x.
Theorem expr_below_correct e o s t : exprBound e<=o -> Below o s t -> evalE e t=evalE e s.
Proof.
  intros Bound [Heap Loc]; induction e; cbn [exprBound] in Bound; cbn [evalE];
    rewrite ?Heap; try reflexivity;
    try (rewrite ?IHe,?IHe1,?IHe2; [reflexivity| |]; lia);
    try (rewrite ?IHe,?IHe1,?IHe2; [reflexivity|]; lia).
  rewrite Loc; [reflexivity|lia].
Qed.
Theorem cond_below_correct c o s t : condBound c<=o -> Below o s t -> evalC c t=evalC c s.
Proof.
  intros Bound Rel; induction c; cbn [condBound] in Bound; cbn [evalC].
  - rewrite (@expr_below_correct e o s t),(@expr_below_correct e0 o s t); try exact Rel; try lia; reflexivity.
  - rewrite IHc1,IHc2; try lia; reflexivity.
  - rewrite IHc1,IHc2; try lia; reflexivity.
  - rewrite IHc; try lia; reflexivity.
Qed.
Theorem warr_below_correct a o s t : warrBound a<=o -> Below o s t -> evalWarr a t=evalWarr a s.
Proof. destruct a; cbn [warrBound evalWarr]; intros Bound Rel; [reflexivity|rewrite (@expr_below_correct e o s t Bound Rel); reflexivity]. Qed.
Theorem args_below_correct es o s t : argsBound es<=o -> Below o s t -> evalArgs es t=evalArgs es s.
Proof.
  intros Bound Rel; induction es as [|e es IH]; [reflexivity|].
  cbn [argsBound] in Bound; cbn [evalArgs]; rewrite (@expr_below_correct e o s t),IH; try exact Rel; try lia; reflexivity.
Qed.
Theorem vars_bound_member xs o : varsBound xs<=o -> forall x,In x xs -> x<o.
Proof. induction xs; cbn [varsBound In]; intros Bound x Member; [contradiction|destruct Member as [->|Member]; [lia|apply IHxs; [lia|exact Member]]]. Qed.
Print Assumptions expr_below_correct.
End AguaLInlineBounds.
