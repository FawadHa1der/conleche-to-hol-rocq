(** State erasure with an explicit representation map on outputs. *)
From ConLeche Require Import BlockInstall CachedState CachedBlockErasure.
Unset Implicit Arguments.
Module CachedMappedErasure.
Import BlockInstallation CachedState CachedBlockErasure.
Definition mapR{A B}(f:A->B)(y:Result A):Result B:=bind y(fun a=>ret(f a)).
Definition Mapped{A B}(f:A->B)(x:CheckCM B)(y:Result A):Prop:=Erases x(mapR f y).
Lemma map_bind:forall A B C(f:B->C)(y:Result A)(k:A->Result B),mapR f(bind y k)=bind y(fun a=>mapR f(k a)).
Proof. intros A B C f[err|a]k;reflexivity. Qed.
Theorem left:forall A B C(f:B->C)(x:CheckCM A)y(k:A->CheckCM C)(l:A->Result B),
  Erases x y->(forall a,Mapped f(k a)(l a))->Mapped f(bindC x k)(bind y l).
Proof. intros;unfold Mapped;rewrite map_bind;apply binds;assumption. Qed.
Theorem mapped:forall A B C D(f:A->B)(g:C->D)(x:CheckCM B)y(k:B->CheckCM D)(l:A->Result C),
  Mapped f x y->(forall a,Mapped g(k(f a))(l a))->Mapped g(bindC x k)(bind y l).
Proof.
  intros A B C D f g x y k l hx hk s;specialize(hx s).
  unfold erase,bindC;destruct y as[err|a];destruct(x s)as[e|[b post]];cbn[mapR bind ret fst snd]in hx|-*;try discriminate.
  - inversion hx;reflexivity.
  - inversion hx;subst b;exact(hk a post).
Qed.
Theorem before_flush:forall A B(f:A->B)(x:CheckCM B)y,Mapped f x y->Mapped f(bindC flushC(fun _=>x))y.
Proof. intros A B f x y h s;exact(h(flushed s)). Qed.
End CachedMappedErasure.
Print Assumptions CachedMappedErasure.mapped.
