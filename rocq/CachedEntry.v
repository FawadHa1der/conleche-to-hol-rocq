(** Exact memoEI/memoBI wrappers from Cached/CoreC.lean. Entry keys contain
    expressions only, never depth or fuel. On a miss the inserted map is read
    from the body's successor state, so recursively learned entries survive.
    Body semantic obligations remain explicit here; these are not a claim
    that a memo hit reproduces a particular fuel-bounded pure run. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CachedMap CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedEntry.
Import BlockInstallation CachedState.
Inductive Unary:=Core|Cheap|Whnf|Infer|InferIO.
Definition getMode field m:=match field with
  |Core=>whnfCoreC m|Cheap=>whnfCoreCheapC m|Whnf=>whnfC m|Infer=>inferC m|InferIO=>inferIOC m end.
Definition putMode field m mp:=match field with
  |Core=>mkModeMemos mp(whnfCoreCheapC m)(whnfC m)(inferC m)(inferIOC m)(defeqC m)
  |Cheap=>mkModeMemos(whnfCoreC m)mp(whnfC m)(inferC m)(inferIOC m)(defeqC m)
  |Whnf=>mkModeMemos(whnfCoreC m)(whnfCoreCheapC m)mp(inferC m)(inferIOC m)(defeqC m)
  |Infer=>mkModeMemos(whnfCoreC m)(whnfCoreCheapC m)(whnfC m)mp(inferIOC m)(defeqC m)
  |InferIO=>mkModeMemos(whnfCoreC m)(whnfCoreCheapC m)(whnfC m)(inferC m)mp(defeqC m)end.
Definition getUnary field s:=getMode field(modeMemos s).
Definition setUnary field s mp:=withModes s(putMode field(modeMemos s)mp)(eagerMemos s).
Definition putBool m mp:=mkModeMemos(whnfCoreC m)(whnfCoreCheapC m)(whnfC m)(inferC m)(inferIOC m)mp.
Definition getBool s:=defeqC(modeMemos s).
Definition setBool s mp:=withModes s(putBool(modeMemos s)mp)(eagerMemos s).
Definition exprPairDec:forall x y:Expr*Expr,{x=y}+{x<>y}.
Proof. decide equality;apply expr_eq_dec. Defined.
Definition memoEI field(f:nat->Expr->CheckCM Expr)d e:CheckCM Expr:=fun s=>
  match CachedMap.get expr_eq_dec(getUnary field s)e with
  |Some v=>ret(v,s)
  |None=>bind(f d e s)(fun p=>let '(v,out):=p in let mp:=getUnary field out in
      ret(v,setUnary field(setUnary field out[])(CachedMap.put expr_eq_dec mp e v)))end.
Definition memoBI(f:nat->Expr->Expr->CheckCM bool)d a b:CheckCM bool:=fun s=>
  match CachedMap.get exprPairDec(getBool s)(a,b)with
  |Some v=>ret(v,s)
  |None=>bind(f d a b s)(fun p=>let '(v,out):=p in let mp:=getBool out in
      ret(v,setBool(setBool out[])(CachedMap.put exprPairDec mp(a,b)v)))end.
Lemma get_set:forall field s mp,getUnary field(setUnary field s mp)=mp.
Proof. intros[]s mp;reflexivity. Qed.
Lemma set_set:forall field s a b,setUnary field(setUnary field s a)b=setUnary field s b.
Proof. intros[]s a b;reflexivity. Qed.
Lemma other_get:forall f g s mp,f<>g ->getUnary g(setUnary f s mp)=getUnary g s.
Proof. intros[][]s mp h;try reflexivity;contradiction. Qed.
Lemma bool_get_set:forall s mp,getBool(setBool s mp)=mp.
Proof. reflexivity. Qed.
Lemma bool_set_set:forall s a b,setBool(setBool s a)b=setBool s b.
Proof. reflexivity. Qed.
Lemma set_unary_independent:forall field s mp,modeIndependent(setUnary field s mp)=modeIndependent s.
Proof. reflexivity. Qed.
Lemma set_bool_independent:forall s mp,modeIndependent(setBool s mp)=modeIndependent s.
Proof. reflexivity. Qed.
Definition UnaryValid field(P:Expr->Expr->Prop)s:=CachedMap.Valid P(getUnary field s).
Definition BoolValid(P:Expr*Expr->bool->Prop)s:=CachedMap.Valid P(getBool s).
Theorem unary_preserves:forall field P f d e s,
  UnaryValid field P s ->
  (forall v out,f d e s=ret(v,out) ->P e v /\UnaryValid field P out) ->
  forall v out,memoEI field f d e s=ret(v,out) ->P e v /\UnaryValid field P out.
Proof.
  intros field P f d e s hs hf v out hr;unfold memoEI in hr.
  destruct(CachedMap.get expr_eq_dec(getUnary field s)e)as[w|]eqn:hg.
  - inversion hr;subst;split;[exact(CachedMap.get_valid expr_eq_dec P _ hs e v hg)|exact hs].
  - destruct(f d e s)as[error|[w post]]eqn:hf';[discriminate|].
    destruct(hf w post eq_refl)as[hv hp];inversion hr;subst;split;[exact hv|].
    unfold UnaryValid;rewrite get_set;apply CachedMap.put_valid;assumption.
Qed.
Theorem bool_preserves:forall P f d a b s,
  BoolValid P s ->
  (forall v out,f d a b s=ret(v,out) ->P(a,b)v /\BoolValid P out) ->
  forall v out,memoBI f d a b s=ret(v,out) ->P(a,b)v /\BoolValid P out.
Proof.
  intros P f d a b s hs hf v out hr;unfold memoBI in hr.
  destruct(CachedMap.get exprPairDec(getBool s)(a,b))as[w|]eqn:hg.
  - inversion hr;subst;split;[exact(CachedMap.get_valid exprPairDec P _ hs(a,b)v hg)|exact hs].
  - destruct(f d a b s)as[error|[w post]]eqn:hf';[discriminate|].
    destruct(hf w post eq_refl)as[hv hp];inversion hr;subst;split;[exact hv|].
    unfold BoolValid;rewrite bool_get_set;apply CachedMap.put_valid;assumption.
Qed.
Theorem unary_miss:forall field f d e s,
  CachedMap.get expr_eq_dec(getUnary field s)e=None ->forall v post,
  f d e s=ret(v,post) ->memoEI field f d e s=
    ret(v,setUnary field post(CachedMap.put expr_eq_dec(getUnary field post)e v)).
Proof. intros;unfold memoEI;rewrite H,H0;cbn[bind ret];rewrite set_set;reflexivity. Qed.
Theorem unary_failure:forall field f d e s error,memoEI field f d e s=inl error <->
  CachedMap.get expr_eq_dec(getUnary field s)e=None /\f d e s=inl error.
Proof.
  intros;unfold memoEI;destruct(CachedMap.get expr_eq_dec(getUnary field s)e);
    [split;[discriminate|intros[h _];discriminate]|].
  destruct(f d e s)as[err|[v post]];cbn[bind].
  - split;[intro h;split;[reflexivity|exact h]|intros[_ h];exact h].
  - split;[discriminate|intros[_ h];discriminate].
Qed.
End CachedEntry.
Print Assumptions CachedEntry.unary_preserves.
Print Assumptions CachedEntry.unary_failure.
