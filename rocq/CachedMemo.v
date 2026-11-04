(** Correctness of a successful-result memo. Errors never enter the cache,
    and a cached result is usable only under its value invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import BlockInstall CachedMap.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMemo.
Import BlockInstallation.
Section Memo.
Context{K A:Type}(eqK:forall x y:K,{x=y}+{x<>y})(compute:K->Result A).
Definition Valid m:=CachedMap.Valid(fun k v=>compute k=ret v)m.
Definition run(m:list(K*A))k:Result(A*list(K*A)):=
  match CachedMap.get eqK m k with
  | Some v=>ret(v,m)
  | None=>bind(compute k)(fun v=>ret(v,CachedMap.put eqK m k v)) end.
Definition erase(r:Result(A*list(K*A))):Result A:=bind r(fun p=>ret(fst p)).
Theorem correct:forall m k,Valid m ->erase(run m k)=compute k.
Proof.
  intros m k hm;unfold run;destruct(CachedMap.get eqK m k)as[v|]eqn:hg.
  - cbn[erase bind ret fst];symmetry;exact(CachedMap.get_valid eqK(fun k v=>compute k=ret v)m hm k v hg).
  - destruct(compute k);reflexivity.
Qed.
Theorem preserves:forall m k v out,Valid m ->run m k=ret(v,out) ->Valid out.
Proof.
  intros m k v out hm hr;unfold run in hr;destruct(CachedMap.get eqK m k)as[w|]eqn:hg.
  - inversion hr;subst;exact hm.
  - destruct(compute k)as[error|w]eqn:hc;[discriminate|].
    inversion hr;subst;apply CachedMap.put_valid;assumption.
Qed.
Theorem success:forall m k v out,Valid m ->run m k=ret(v,out) ->compute k=ret v /\Valid out.
Proof.
  intros m k v out hm hr;split;[|eapply preserves;eauto].
  pose proof(correct m k hm)as h;rewrite hr in h;exact(eq_sym h).
Qed.
Theorem failure:forall m k error,Valid m ->(run m k=inl error <->compute k=inl error).
Proof.
  intros m k error hm;pose proof(correct m k hm)as h.
  destruct(run m k)as[err|[v out]];cbn[erase bind ret fst]in h;rewrite <-h;split;intro hh;inversion hh;reflexivity.
Qed.
Theorem keys:forall m k v out,NoDup(map fst m) ->run m k=ret(v,out) ->NoDup(map fst out).
Proof.
  intros m k v out hn hr;unfold run in hr;destruct(CachedMap.get eqK m k)as[w|];[inversion hr;subst;assumption|].
  destruct(compute k);[discriminate|];inversion hr;subst;apply CachedMap.put_nodup;assumption.
Qed.
End Memo.
End CachedMemo.
Print Assumptions CachedMemo.success.
Print Assumptions CachedMemo.failure.
