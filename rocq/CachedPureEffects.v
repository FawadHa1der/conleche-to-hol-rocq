(** Exact state preservation for cached wrappers around pure source
    operations. Unlike result erasure, this relation retains the final
    cache state and is compositional without functional extensionality. *)
From ConLeche Require Import BlockInstall CachedState CachedDeclarationChecks CachedBlockOps.
Unset Implicit Arguments.
Module CachedPureEffects.
Import BlockInstallation CachedState.
Definition Pure{A}(x:CheckCM A)(y:Result A):Prop:=forall s,x s=CachedDeclarationChecks.lift y s.
Theorem lifts:forall A(y:Result A),Pure(CachedDeclarationChecks.lift y)y.
Proof. intros A y s;reflexivity. Qed.
Theorem returns:forall A(a:A),Pure(retC a)(ret a).
Proof. intros A a s;reflexivity. Qed.
Theorem binds:forall A B(x:CheckCM A)y(f:A->CheckCM B)(g:A->Result B),
  Pure x y->(forall a,Pure(f a)(g a))->Pure(bindC x f)(bind y g).
Proof.
  intros A B x y f g hx hf s;unfold bindC;rewrite hx;destruct y as[err|a];cbn[CachedDeclarationChecks.lift bind ret fst snd];[reflexivity|apply hf].
Qed.
Theorem success:forall A(x:CheckCM A)y,Pure x y->forall s a out,x s=ret(a,out)->y=ret a/\out=s.
Proof. intros A x y h s a out hr;rewrite h in hr;destruct y;[discriminate|inversion hr;subst;auto]. Qed.
End CachedPureEffects.
Print Assumptions CachedPureEffects.success.
