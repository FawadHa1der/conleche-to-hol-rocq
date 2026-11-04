(** The run-backed cache invariant feeds the existing proved source-core
    semantics. In particular IO entries yield only IO claims. No equality
    between a cache hit and the caller's current fuel is assumed. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall MajorPreparation
  CoreReduction CoreKnot SourceClaims SourceKnot CachedState CachedEntry CachedInvariant.
Unset Implicit Arguments.
Module CachedHitSound.
Import BlockInstallation CachedState CachedEntry CachedInvariant.
Section Sound.
Context{V:Type}`{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(mode:CheckMode).
Hypothesis source:forall fuel,SourceKnot.Sound env m phi(CoreKnot.pureKnot mode fuel).
Definition UnaryClaim field d e v:=match field with
  |Core|Cheap|Whnf=>SourceClaims.Red env m phi d e v
  |Infer=>SourceClaims.Full env m phi d e v
  |InferIO=>SourceClaims.IO env m phi d e v end.
Theorem backed_unary:forall field e v,UnaryBacked mode env field e v ->forall d,
  MajorPreparation.wscopedB d e=true ->UnaryClaim field d e v.
Proof.
  intros field e v[fuel hf]d hw;specialize(hf d hw);destruct field;cbn[unaryCall]in hf.
  - exact(SourceKnot.core_sound env m phi _ (source fuel)false d e v hf).
  - exact(SourceKnot.core_sound env m phi _ (source fuel)true d e v hf).
  - exact(SourceKnot.whnf_sound env m phi _ (source fuel)d e v hf).
  - exact(SourceKnot.infer_sound env m phi _ (source fuel)d e v hf).
  - exact(SourceKnot.io_sound env m phi _ (source fuel)d e v hf).
Qed.
Theorem backed_equality:forall a b,BoolBacked mode env(a,b)true ->forall d,
  MajorPreparation.wscopedB d a=true ->MajorPreparation.wscopedB d b=true ->SourceClaims.DefEq env m phi d a b.
Proof.
  intros a b[fuel hf]d ha hb;exact(SourceKnot.defeq_sound env m phi _ (source fuel)d a b(hf d ha hb)).
Qed.
Theorem unary_hit_sound:forall s field e v d,CSOK mode env s ->
  CachedMap.CachedMap.get SyntaxEquality.expr_eq_dec(getUnary field s)e=Some v ->
  MajorPreparation.wscopedB d e=true ->UnaryClaim field d e v.
Proof.
  intros s field e v d hs hh hw;apply backed_unary;[|exact hw].
  exact(unary_hit mode env(modeMemos s)field e v(plain _ _ _ hs)hh).
Qed.
Theorem equality_hit_sound:forall s a b d,CSOK mode env s ->
  CachedMap.CachedMap.get exprPairDec(getBool s)(a,b)=Some true ->
  MajorPreparation.wscopedB d a=true ->MajorPreparation.wscopedB d b=true ->SourceClaims.DefEq env m phi d a b.
Proof.
  intros s a b d hs hh ha hb;apply backed_equality;[|exact ha|exact hb].
  exact(bool_hit mode env(modeMemos s)a b true(plain _ _ _ hs)hh).
Qed.
End Sound.
End CachedHitSound.
Print Assumptions CachedHitSound.unary_hit_sound.
Print Assumptions CachedHitSound.equality_hit_sound.
