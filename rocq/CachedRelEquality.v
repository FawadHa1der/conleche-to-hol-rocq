(** Related cached runs with equal observable continuations give exact
    execution equality, including failures and successor cache states. *)
From ConLeche Require Import Syntax CachedState CachedPointwise CachedRelRun.
Unset Implicit Arguments.
Module CachedRelEquality.
Theorem same A(x y:CachedState.CheckCM A):CachedRelRun.Rel eq x y->CachedPointwise.Same x y.
Proof.
 intros Related s;destruct(Related s)as[[e[X Y]]|[u[v[out[X[Y Equal]]]]]];
 [rewrite X,Y;reflexivity|subst v;rewrite X,Y;reflexivity].
Qed.
Theorem bind A B(R:A->A->Prop)x y(f g:A->CachedState.CheckCM B):
 CachedRelRun.Rel R x y->(forall u v,R u v->CachedPointwise.Same(f u)(g v))->
 CachedPointwise.Same(CachedState.bindC x f)(CachedState.bindC y g).
Proof.
 intros Related Next;apply same,(CachedRelRun.bind A B R);[exact Related|].
 intros u v Pair;apply CachedRelRun.of_same,Next;exact Pair.
Qed.
End CachedRelEquality.
Print Assumptions CachedRelEquality.bind.
