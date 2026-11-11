(** Stored canonical fields keep their readings in the current model.
    Their raw name support is established at installation; source model
    extension then transports every domain without a typing oracle. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  OpenTyping HoleMono ResolvedReading SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrozenFields.
Import BlockInstallation OpenTyping.
Lemma close_support:forall e env,constsResolve env e=true->forall d k,constsResolve env(closeN d k e)=true.
Proof.
  induction e;intros env support d k;cbn[constsResolve closeN]in *;try reflexivity;try exact support.
  - apply andb_true_iff in support as[left right];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in support as[left right];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in support as[left right];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in support as[pair right];apply andb_true_iff in pair as[left middle].
    rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in support as[name term];rewrite name,IHe by assumption;reflexivity.
Qed.
Lemma telescope_support:forall fs tail env,constsResolve env(InductiveBlocks.mkPis fs tail)=true->
  Forall(fun f=>constsResolve env f=true)fs.
Proof.
  induction fs;intros tail env support;[constructor|].
  cbn[InductiveBlocks.mkPis constsResolve]in support;apply andb_true_iff in support as[head rest].
  constructor;[exact head|apply(IHfs tail env);exact rest].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(frozen:Env)(values:Name->(Name->nat)->V)(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds frozen values env cval.
Lemma fits_supported:forall fs,Forall(fun f=>constsResolve frozen f=true)fs->forall phi rho xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs<->HoleMonotonicity.SpineFit values frozen phi rho fs xs.
Proof.
  intros fs support;induction support as[|f fs supported rest IH];intros phi rho[|x xs];try reflexivity.
  cbn[HoleMonotonicity.SpineFit];rewrite(ResolvedReading.interp_resolved values cval frozen env
    (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)f supported phi rho),IH;reflexivity.
Qed.
Theorem canonical:forall a d fs tail,constsResolve frozen a=true->
  readAt d a=InductiveBlocks.mkPis fs tail->forall phi rho xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs<->HoleMonotonicity.SpineFit values frozen phi rho fs xs.
Proof.
  intros a d fs tail support reading;apply fits_supported;apply(telescope_support fs tail frozen).
  rewrite <-reading;apply close_support;exact support.
Qed.
End Reading.
End NestedFrozenFields.
Print Assumptions NestedFrozenFields.canonical.
