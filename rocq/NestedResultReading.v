(** Result-index readings under the same simultaneous substitution used
    for nested constructor fields. This uses the raw spine syntax and
    binder bounds, never injectivity of semantic application or Pi. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono CtorReturn ParameterReading ParameterResultReading ReplacementReading FreeReplacementReading
  SourcePreservingLevels NestedFrameCrest NestedFrameFields NestedSubstitutionReading NestedTelescopeSubstitution NestedResultSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedResultReading.
Import BlockInstallation BlockPositivity OpenTyping.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Hypothesis congruent:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Lemma shift:forall(xs:list V)rho,WholeApplicationReading.ShiftFrame(length xs)(HoleMonotonicity.consList xs rho)rho.
Proof. intros xs rho i;rewrite ConstructorReturnReading.consList_high by lia;f_equal;lia. Qed.
Theorem arguments:forall raw np k nf c ids f ks us d source target h annotation,
  fvarRange raw<=np+k->bvarBound raw<=nf->c<k->
  closeN(np+k)nf raw=mkAppN(EBVar(nf+(k-1-c)))ids->f(np+c)=Some(EFVar h annotation)->
  (forall i image,f i=Some image->bvarBound image=0)->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f(np+k)d source target->
  forall xs,length xs=nf->
  map(fun e=>interp cval env phi(HoleMonotonicity.consList xs target)(closeN d nf e))
    (getAppArgs(NestedTelescopeSubstitution.transformed f ks us raw))=
  map(interp cval env(UniverseCompare.substFn phi ks us)(HoleMonotonicity.consList xs source))ids.
Proof.
  intros raw np k nf c ids f ks us d source target h annotation range bound member canonical image closed images xs size.
  destruct(NestedResultSyntax.canonical_head raw np k nf c ids range bound member canonical)as[ty head].
  rewrite(NestedResultSyntax.transformed_args raw(np+c)ty f ks us h annotation head image),map_map.
  rewrite <-(NestedResultSyntax.canonical_args raw np k nf c ids canonical),map_map.
  apply map_ext_in;intros e inside.
  destruct(ParameterResultReading.args_bounds raw(np+k)nf range bound e inside)as[erange ebound].
  unfold NestedTelescopeSubstitution.transformed.
  rewrite(FreeVariableReplacementReading.replaceFVars_read cval env phi f(np+k)d source target closed images
    (instantiateLevels ks us e)nf(HoleMonotonicity.consList xs source)(HoleMonotonicity.consList xs target)
    ltac:(rewrite NestedFrameCrest.levels_range;exact erange)
    ltac:(rewrite NestedSubstitutionReading.bounded_levels;exact ebound)
    ltac:(rewrite <-size;apply shift)ltac:(rewrite <-size;apply shift)
    ltac:(intros i limit;apply ConstructorReturnReading.consList_low;lia)).
  rewrite NestedSubstitutionReading.close_levels;apply SourcePreservingLevels.value;exact congruent.
Qed.
End Reading.
End NestedResultReading.
Print Assumptions NestedResultReading.arguments.
