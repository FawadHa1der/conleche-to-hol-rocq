(** Exact simultaneous substitution gives each canonical field domain,
    including all preceding binders, in the preserving level valuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity
  OpenTyping ReplacementReading FreeReplacementReading SourcePreservingLevels NestedFrameCrest
  NestedSubstitutionReading NestedTelescopeSubstitution TelescopeDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSubstitutionDomains.
Import BlockInstallation BlockPositivity OpenTyping NestedTelescopeSubstitution.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Hypothesis congruent:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Variables(f:nat->option Expr)(ds dt:nat)(source target:nat->V)(ks:list Name)(us:list Level).
Hypothesis images_closed:forall i h,f i=Some h->bvarBound h=0.
Hypothesis images:FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target.
Theorem domains:forall fs k,FieldsScope ds k fs->forall rho rho',
  WholeApplicationReading.ShiftFrame k rho source->WholeApplicationReading.ShiftFrame k rho' target->
  FreeVariableReplacementReading.BoundFrame k rho rho'->
  TelescopeDomainReading.Equal(interp cval env phi)(interp cval env(UniverseCompare.substFn phi ks us))rho' rho
    (closedFields dt k(map(transformed f ks us)fs))(closedFields ds k fs).
Proof.
  induction fs as[|a fs IH];intros k scope rho rho' frame frame' agree;[exact I|].
  destruct scope as[range[bound rest]];split.
  - unfold transformed;rewrite(FreeVariableReplacementReading.replaceFVars_read cval env phi f ds dt source target
      images_closed images(instantiateLevels ks us a)k rho rho'
      ltac:(rewrite NestedFrameCrest.levels_range;exact range)
      ltac:(rewrite NestedSubstitutionReading.bounded_levels;exact bound)frame frame' agree).
    rewrite NestedSubstitutionReading.close_levels;apply SourcePreservingLevels.value;exact congruent.
  - intros x member;apply IH;[exact rest| | |].
    + apply WholeApplicationReading.shiftFrame_push;exact frame.
    + apply WholeApplicationReading.shiftFrame_push;exact frame'.
    + apply FreeVariableReplacementReading.boundFrame_push;exact agree.
Qed.
Theorem base:forall fs,FieldsScope ds 0 fs->
  TelescopeDomainReading.Equal(interp cval env phi)(interp cval env(UniverseCompare.substFn phi ks us))target source
    (closedFields dt 0(map(transformed f ks us)fs))(closedFields ds 0 fs).
Proof.
  intros fs scoped;apply domains;[exact scoped|apply WholeApplicationReading.shiftFrame_zero|
    apply WholeApplicationReading.shiftFrame_zero|intros i bound;lia].
Qed.
End Reading.
End NestedSubstitutionDomains.
Print Assumptions NestedSubstitutionDomains.base.
