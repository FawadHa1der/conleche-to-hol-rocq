(** The concrete installed basis values respect exactly the declared
    universe names of their actual pinned former records. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall SourceBasisFacts SourceBasisStored StoredLfpDatum StoredFormerLevels
  SourceBasisEnvironment SourceInstalledInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisLevels.
Import BlockInstallation.
Module B:=BasisSyntax.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem loaded:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  forall kind,SourceBasisFacts.Loaded env kind->
  StoredFormerLevels.Coverage env(em_cval model)(SourceBasisStored.blocks C M H kind).
Proof.
  intros env model installed kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]];intros m hm;assert(m=0)by(change(m<1)in hm;lia);subst m.
  - eexists _,_;split.
    + exact(present B.eqRaw(or_introl eq_refl)).
    + intro psi;change(em_cval model eqName(Level_substFn psi[uParamName][LParam uParamName])=em_cval model eqName psi).
      rewrite!(SourceInstalledInvariant.agreement C M H env model installed eqName B.eqRaw
        (present B.eqRaw(or_introl eq_refl))eq_refl),!SourceBasisEnvironment.eq_value;reflexivity.
  - eexists _,_;split.
    + exact(present B.natRaw(or_introl eq_refl)).
    + intro psi;change(em_cval model natName(Level_substFn psi[][])=em_cval model natName psi).
      rewrite!(SourceInstalledInvariant.agreement C M H env model installed natName B.natRaw
        (present B.natRaw(or_introl eq_refl))eq_refl),!SourceBasisEnvironment.nat_value;reflexivity.
  - eexists _,_;split.
    + exact(present B.emptyRaw(or_introl eq_refl)).
    + intro psi;change(em_cval model emptyName(Level_substFn psi[][])=em_cval model emptyName psi).
      rewrite!(@em_empty_empty V ST env model B.emptyRaw _ (present B.emptyRaw(or_introl eq_refl)));reflexivity.
  - eexists _,_;split.
    + exact(present B.falseRaw(or_introl eq_refl)).
    + intro psi;change(em_cval model falseName(Level_substFn psi[][])=em_cval model falseName psi).
      rewrite!(@em_false_empty V ST env model B.falseRaw _ (present B.falseRaw(or_introl eq_refl)));reflexivity.
Qed.
End Basis.
End SourceBasisLevels.
Print Assumptions SourceBasisLevels.loaded.
