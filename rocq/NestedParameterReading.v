(** Arbitrary checked key expressions specialize a frozen raw former
    telescope at their actual values. Typehood and the residual reading
    follow from the fitting parameter spine, including level substitution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono SourceFrame ParameterReading
  ParameterSubstitutionTyping DeclaredCrestReading CtorReturn SourceConstructorResidual
  SourceModelExtension NestedFrameCrest NestedSubstitutionReading NestedFrozenLevels.
Import ListNotations.
Unset Implicit Arguments.
Module NestedParameterReading.
Import BlockInstallation BlockPositivity OpenTyping.
Theorem strip_support:forall n e fs tail,InductiveBlocks.stripPis n e=Some(fs,tail)->forall env,
  constsResolve env e=true->Forall(fun f=>constsResolve env f=true)fs/\constsResolve env tail=true.
Proof.
  induction n;intros e fs tail strip env support;cbn[InductiveBlocks.stripPis]in strip.
  - inversion strip;subst;split;[constructor|exact support].
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs z]|]eqn:next;try discriminate.
    inversion strip;subst;cbn[constsResolve]in support;apply andb_true_iff in support as[head rest].
    destruct(IHn _ _ _ next env rest)as[fields tailSupport];split;[constructor;assumption|exact tailSupport].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(frozen:Env)(values:Name->(Name->nat)->V)(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds frozen values env cval.
Hypothesis congruent:forall n psi psi',(forall p,psi p=psi' p)->values n psi=values n psi'.
Theorem specialized:forall e args fs tail ty hi ks us phi rho base,
  hasFvar e=false->bvarBound e=0->constsResolve frozen e=true->
  InductiveBlocks.stripPis(length args)e=Some(fs,tail)->
  instPisWith args(instantiateLevels ks us e)=Some ty->
  Forall(SourceFrame.Frame hi)args->
  (forall a,In a args->WellDenoted cval env phi rho(readAt hi a))->
  WellDenoted values frozen(UniverseCompare.substFn phi ks us)base e->
  IsTy(interp values frozen(UniverseCompare.substFn phi ks us)base e)->
  HoleMonotonicity.SpineFit values frozen(UniverseCompare.substFn phi ks us)base fs
    (NestedSubstitutionReading.readValues cval env phi hi rho args)->
  FlatPositivityMono.TypeAt cval env phi rho hi ty/\
  interp cval env phi rho(readAt hi ty)=
    interp values frozen(UniverseCompare.substFn phi ks us)
      (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi rho args)base)tail.
Proof.
  intros e args fs tail ty hi ks us phi rho base closed bounded support strip opened frames arguments denoted istype fitted.
  assert(range:fvarRange e=0)by(apply NestedFrameCrest.closed_range;exact closed).
  assert(scoped:forall a,In a args->fvarRange a<=hi/\bvarBound a=0).
  { intros a member;destruct(proj1(Forall_forall _ _)frames a member)as[scope[bound rest]];
    split;[apply SourceFrame.wscoped_range;exact scope|exact bound]. }
  pose proof(SourceConstructorResidual.strip_levels _ _ _ _ ks us strip)as instantiated.
  destruct(strip_support _ _ _ _ strip frozen support)as[fieldSupport tailSupport].
  destruct(NestedFrozenLevels.typed frozen values env cval extension congruent e phi ks us base denoted istype)as[current typed].
  assert(fit:HoleMonotonicity.SpineFit cval env phi base(map(instantiateLevels ks us)fs)
    (NestedSubstitutionReading.readValues cval env phi hi rho args)).
  { apply(NestedFrozenLevels.fits frozen values env cval extension congruent fs fieldSupport phi ks us base);exact fitted. }
  split.
  - exact(ParameterSubstitutionTyping.specialized_type cval env phi args(instantiateLevels ks us e)ty
      (map(instantiateLevels ks us)fs)(instantiateLevels ks us tail)hi scoped
      ltac:(rewrite NestedFrameCrest.levels_range;exact range)
      ltac:(rewrite NestedSubstitutionReading.bounded_levels;exact bounded)instantiated opened base rho current typed arguments fit).
  - rewrite(ParameterTelescopeReading.instPisWith_read cval env phi args(instantiateLevels ks us e)ty
      (map(instantiateLevels ks us)fs)(instantiateLevels ks us tail)hi scoped
      ltac:(rewrite NestedFrameCrest.levels_range,range;lia)
      ltac:(rewrite NestedSubstitutionReading.bounded_levels;exact bounded)instantiated opened rho).
    destruct(ParameterTelescopeReading.stripPis_bounds _ _ _ _ strip 0 0 ltac:(lia)ltac:(lia))as[tailRange tailBound].
    rewrite DeclaredConstructorReading.closeN_no_free by(rewrite NestedFrameCrest.levels_range;lia).
    rewrite(NestedFrozenLevels.value frozen values env cval extension congruent tail tailSupport phi ks us).
    apply(DeclaredConstructorReading.interp_range_ext values frozen(UniverseCompare.substFn phi ks us)tail(length args)ltac:(lia)).
    intros i bound;apply ConstructorReturnReading.consList_low;unfold NestedSubstitutionReading.readValues;rewrite length_map;exact bound.
Qed.
End Reading.
End NestedParameterReading.
Print Assumptions NestedParameterReading.specialized.
