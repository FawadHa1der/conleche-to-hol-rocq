(** Exact state-preserving correspondence with a representation map.
    This retains both the full source error and the final cache state. *)
From ConLeche Require Import BlockInstall CachedState CachedDeclarationChecks CachedPureEffects CachedMappedErasure.
Unset Implicit Arguments.
Module CachedMappedEffects.
Import BlockInstallation CachedState CachedPureEffects CachedMappedErasure.
Definition Mapped{A B}(f:A->B)(x:CheckCM B)(y:Result A):Prop:=Pure x(mapR f y).
Theorem returns:forall A B(f:A->B)a,Mapped f(retC(f a))(ret a).
Proof. intros;apply CachedPureEffects.returns. Qed.
Theorem left:forall A B C(f:B->C)(x:CheckCM A)y(k:A->CheckCM C)(l:A->Result B),
  Pure x y->(forall a,Mapped f(k a)(l a))->Mapped f(bindC x k)(bind y l).
Proof. intros;unfold Mapped;rewrite map_bind;apply CachedPureEffects.binds;assumption. Qed.
Theorem mapped:forall A B C D(f:A->B)(g:C->D)(x:CheckCM B)y(k:B->CheckCM D)(l:A->Result C),
  Mapped f x y->(forall a,Mapped g(k(f a))(l a))->Mapped g(bindC x k)(bind y l).
Proof.
  intros A B C D f g x y k l hx hk s;unfold bindC;rewrite hx;destruct y as[err|a];
    cbn[mapR bind ret CachedDeclarationChecks.lift fst snd];[reflexivity|exact(hk a s)].
Qed.
Theorem success:forall A B(f:A->B)(x:CheckCM B)y,Mapped f x y->forall s v out,x s=ret(v,out)->
  exists a,y=ret a/\v=f a/\out=s.
Proof.
  intros A B f x y h s v out hr;rewrite h in hr;destruct y as[err|a];[discriminate|inversion hr;exists a;auto].
Qed.
End CachedMappedEffects.
Print Assumptions CachedMappedEffects.success.
