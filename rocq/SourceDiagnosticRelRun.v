(** Source RelRun: equal errors or related results with exactly the same
    successor cached state. No accepting-run or semantic-state premise. *)
From ConLeche Require Import Syntax SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticRelRun.
Import SourceDiagnosticState.
Definition Rel{A}(R:A->A->Prop)(x y:CheckCM A):=forall s,
 (exists e,x s=inl e/\y s=inl e)\/
 (exists u v out,x s=SourceDiagnosticResult.ret(u,out)/\y s=SourceDiagnosticResult.ret(v,out)/\R u v).
Theorem of_same A(x y:CheckCM A):SourceDiagnosticPointwise.Same x y->Rel eq x y.
Proof.
 intros Same s;rewrite Same;destruct(y s)as[e|[v out]];
 [left;exists e;split;reflexivity|right;exists v,v,out;repeat split;reflexivity].
Qed.
Theorem pure A(R:A->A->Prop)u v:R u v->Rel R(SourceDiagnosticState.ret u)(SourceDiagnosticState.ret v).
Proof. intros Related s;right;exists u,v,s;repeat split;try reflexivity;exact Related. Qed.
Theorem error A(R:A->A->Prop)e:Rel R(fun _=>inl e)(fun _=>inl e).
Proof. intro s;left;exists e;split;reflexivity. Qed.
Theorem bind A B(R:A->A->Prop)(T:B->B->Prop)x y f g:
 Rel R x y->(forall u v,R u v->Rel T(f u)(g v))->Rel T(SourceDiagnosticState.bind x f)(SourceDiagnosticState.bind y g).
Proof.
 intros Bound Next s;unfold SourceDiagnosticState.bind;destruct(Bound s)as[[e[X Y]]|[u[v[out[X[Y Related]]]]]];rewrite X,Y.
 - left;exists e;split;reflexivity.
 - exact(Next u v Related out).
Qed.
Theorem bind_same A B(T:B->B->Prop)(x y:CheckCM A)f g:
 SourceDiagnosticPointwise.Same x y->(forall u,Rel T(f u)(g u))->Rel T(SourceDiagnosticState.bind x f)(SourceDiagnosticState.bind y g).
Proof.
 intros Same Next;apply(bind A B eq T x y f g);[apply of_same;exact Same|intros u v Equal;subst v;apply Next].
Qed.
Theorem weaken A(R T:A->A->Prop)x y:(forall u v,R u v->T u v)->Rel R x y->Rel T x y.
Proof.
 intros Imp Related s;destruct(Related s)as[Failure|[u[v[out[X[Y Ruv]]]]]];
 [left;exact Failure|right;exists u,v,out;repeat split;try assumption;apply Imp;exact Ruv].
Qed.
Theorem success A(R:A->A->Prop)x y:Rel R x y->forall s u out,x s=SourceDiagnosticResult.ret(u,out)->
 exists v,y s=SourceDiagnosticResult.ret(v,out)/\R u v.
Proof.
 intros Related s u out Accepted;destruct(Related s)as[[e[X Y]]|[u'[v[out'[X[Y Ruv]]]]]];
 [rewrite Accepted in X;discriminate|rewrite Accepted in X;injection X;intros;subst;exists v;split;assumption].
Qed.
End SourceDiagnosticRelRun.
Print Assumptions SourceDiagnosticRelRun.bind.
Print Assumptions SourceDiagnosticRelRun.success.
