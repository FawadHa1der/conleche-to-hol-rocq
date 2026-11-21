(** Related cached runs with equal observable continuations give exact
    execution equality, including failures and successor cache states. *)
From ConLeche Require Import Syntax SourceDiagnosticState SourceDiagnosticPointwise SourceDiagnosticRelRun.
Unset Implicit Arguments.
Module SourceDiagnosticRelEquality.
Theorem same A(x y:SourceDiagnosticState.CheckCM A):SourceDiagnosticRelRun.Rel eq x y->SourceDiagnosticPointwise.Same x y.
Proof.
 intros Related s;destruct(Related s)as[[e[X Y]]|[u[v[out[X[Y Equal]]]]]];
 [rewrite X,Y;reflexivity|subst v;rewrite X,Y;reflexivity].
Qed.
Theorem bind A B(R:A->A->Prop)x y(f g:A->SourceDiagnosticState.CheckCM B):
 SourceDiagnosticRelRun.Rel R x y->(forall u v,R u v->SourceDiagnosticPointwise.Same(f u)(g v))->
 SourceDiagnosticPointwise.Same(SourceDiagnosticState.bind x f)(SourceDiagnosticState.bind y g).
Proof.
 intros Related Next;apply same,(SourceDiagnosticRelRun.bind A B R);[exact Related|].
 intros u v Pair;apply SourceDiagnosticRelRun.of_same,Next;exact Pair.
Qed.
End SourceDiagnosticRelEquality.
Print Assumptions SourceDiagnosticRelEquality.bind.
