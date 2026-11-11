(** Source-preserving universe substitution and frozen model growth for
    raw nested signatures. Missing level parameters retain their values;
    no default-zero substitution is used in these equations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockInstall
  HoleMono SourceResolveSyntax ResolvedReading SourceModelExtension SourcePreservingLevels.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrozenLevels.
Import BlockInstallation.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(frozen:Env)(values:Name->(Name->nat)->V)(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds frozen values env cval.
Hypothesis congruent:forall n psi psi',(forall p,psi p=psi' p)->values n psi=values n psi'.
Theorem value:forall e,constsResolve frozen e=true->forall phi ks us rho,
  interp cval env phi rho(instantiateLevels ks us e)=
  interp values frozen(UniverseCompare.substFn phi ks us)rho e.
Proof.
  intros e supported phi ks us rho.
  rewrite(ResolvedReading.interp_resolved values cval frozen env
    (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)
    (instantiateLevels ks us e)ltac:(rewrite SourceResolveSyntax.levels;exact supported)phi rho).
  apply SourcePreservingLevels.value;exact congruent.
Qed.
Theorem typed:forall e phi ks us rho,
  WellDenoted values frozen(UniverseCompare.substFn phi ks us)rho e->
  IsTy(interp values frozen(UniverseCompare.substFn phi ks us)rho e)->
  WellDenoted cval env phi rho(instantiateLevels ks us e)/\IsTy(interp cval env phi rho(instantiateLevels ks us e)).
Proof.
  intros e phi ks us rho denoted istype.
  assert(old:WellDenoted values frozen phi rho(instantiateLevels ks us e)).
  { apply(SourcePreservingLevels.denotation values frozen congruent phi ks us e rho);exact denoted. }
  destruct(SourceModelExtension.denotation _ _ _ _ extension _ _ _ old)as[equal current];split;[exact current|].
  rewrite equal,SourcePreservingLevels.value by exact congruent;exact istype.
Qed.
Theorem fits:forall fs,Forall(fun e=>constsResolve frozen e=true)fs->forall phi ks us rho xs,
  HoleMonotonicity.SpineFit cval env phi rho(map(instantiateLevels ks us)fs)xs<->
  HoleMonotonicity.SpineFit values frozen(UniverseCompare.substFn phi ks us)rho fs xs.
Proof.
  intros fs support;induction support as[|f fs supported rest IH];intros phi ks us rho[|x xs];try reflexivity.
  cbn[map HoleMonotonicity.SpineFit];rewrite(value f supported),IH;reflexivity.
Qed.
End Reading.
End NestedFrozenLevels.
Print Assumptions NestedFrozenLevels.typed.
Print Assumptions NestedFrozenLevels.fits.
