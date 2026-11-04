(** Stored-data cache effects preserve the complete source CSOK invariant,
    not merely the field they update. Indexed lookup is related pointwise
    to the source environment, so no function-extensionality axiom is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedMap CachedMemo CachedState
  CachedStored CachedLevels CachedBulk CachedInvariant.
Unset Implicit Arguments.
Module CachedStoredEffects.
Import BlockInstallation CachedState CachedInvariant.
Lemma map_transfer:forall K A(P Q:K->A->Prop)mp,
  (forall k v,P k v ->Q k v) ->CachedMap.Valid P mp ->CachedMap.Valid Q mp.
Proof.
  intros K A P Q mp h hm;induction hm;constructor;[apply h;exact H|exact IHhm].
Qed.
Theorem stored_transfer:forall f g,(forall n,f n=g n) ->forall s,
  CachedStored.Valid f s ->CachedStored.Valid g s.
Proof.
  intros f g he s hs;constructor.
  - eapply map_transfer;[|exact(CachedStored.typesValid _ _ hs)].
    intros k v hv;rewrite <-(CachedStored.type_ext f g he k);exact hv.
  - eapply map_transfer;[|exact(CachedStored.valuesValid _ _ hs)].
    intros k v hv;rewrite <-(CachedStored.value_ext f g he k);exact hv.
  - eapply map_transfer;[|exact(CachedStored.rulesValid _ _ hs)].
    intros k v hv;rewrite <-(CachedStored.rhs_ext f g he k);exact hv.
Qed.
Section Effects.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Lemma stored_indexed:forall s,CSOK mode env s ->CachedStored.Valid(SourceIndex.find fe)s.
Proof. intros s hs;apply(stored_transfer(Env_find env)(SourceIndex.find fe));[intro n;symmetry;apply lookup|exact(stored _ _ _ hs)]. Qed.
Theorem types:forall s n us v out,CSOK mode env s ->CachedStored.constTyAtM fe n us s=ret(v,out) ->
  CSOK mode env out /\CachedStored.typeAt(Env_find env)(n,us)=ret v.
Proof.
  intros s n us v out hs hr;pose proof(stored_indexed s hs)as hi.
  pose proof(CachedStored.types_preserve fe s n us v out hi hr)as hp.
  pose proof(CachedStored.types_correct fe s n us hi)as hc;rewrite hr in hc.
  rewrite(CachedStored.type_ext _ _ lookup(n,us))in hc;split;[|exact(eq_sym hc)].
  unfold CachedStored.constTyAtM in hr.
  destruct(CachedMemo.run constKeyDec(CachedStored.typeAt(SourceIndex.find fe))(constTyAt s)(n,us))as[error|[w mp]];
    [discriminate|];inversion hr;subst;constructor.
  - apply(stored_transfer(SourceIndex.find fe)(Env_find env)lookup);exact hp.
  - destruct(levels _ _ _ hs);constructor;assumption.
  - exact(nonzero _ _ _ hs).
  - exact(instantiation _ _ _ hs).
  - exact(plain _ _ _ hs).
  - exact(eager _ _ _ hs).
Qed.
Theorem values:forall s n us v out,CSOK mode env s ->CachedStored.constValAtM fe n us s=ret(v,out) ->
  CSOK mode env out /\CachedStored.valueAt(Env_find env)(n,us)=ret v.
Proof.
  intros s n us v out hs hr;pose proof(stored_indexed s hs)as hi.
  pose proof(CachedStored.values_preserve fe s n us v out hi hr)as hp.
  pose proof(CachedStored.values_correct fe s n us hi)as hc;rewrite hr in hc.
  rewrite(CachedStored.value_ext _ _ lookup(n,us))in hc;split;[|exact(eq_sym hc)].
  unfold CachedStored.constValAtM in hr.
  destruct(CachedMemo.run constKeyDec(CachedStored.valueAt(SourceIndex.find fe))(constValAt s)(n,us))as[error|[w mp]];
    [discriminate|];inversion hr;subst;constructor.
  - apply(stored_transfer(SourceIndex.find fe)(Env_find env)lookup);exact hp.
  - destruct(levels _ _ _ hs);constructor;assumption.
  - exact(nonzero _ _ _ hs).
  - exact(instantiation _ _ _ hs).
  - exact(plain _ _ _ hs).
  - exact(eager _ _ _ hs).
Qed.
Theorem rules:forall s c j us v out,CSOK mode env s ->CachedStored.ruleRhsAtM fe c j us s=ret(v,out) ->
  CSOK mode env out /\CachedStored.rhsAt(Env_find env)(c,j,us)=ret v.
Proof.
  intros s c j us v out hs hr;pose proof(stored_indexed s hs)as hi.
  pose proof(CachedStored.rules_preserve fe s c j us v out hi hr)as hp.
  pose proof(CachedStored.rules_correct fe s c j us hi)as hc;rewrite hr in hc.
  rewrite(CachedStored.rhs_ext _ _ lookup(c,j,us))in hc;split;[|exact(eq_sym hc)].
  unfold CachedStored.ruleRhsAtM in hr.
  destruct(CachedMemo.run ruleKeyDec(CachedStored.rhsAt(SourceIndex.find fe))(ruleRhsAt s)(c,j,us))as[error|[w mp]];
    [discriminate|];inversion hr;subst;constructor.
  - apply(stored_transfer(SourceIndex.find fe)(Env_find env)lookup);exact hp.
  - destruct(levels _ _ _ hs);constructor;assumption.
  - exact(nonzero _ _ _ hs).
  - exact(instantiation _ _ _ hs).
  - exact(plain _ _ _ hs).
  - exact(eager _ _ _ hs).
Qed.
End Effects.
End CachedStoredEffects.
Print Assumptions CachedStoredEffects.types.
Print Assumptions CachedStoredEffects.rules.
