(** Original declared constructor indices agree with the frozen retained
    result indices at the true carrier, from the constructed companions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono FlatConstructorInstall SourceFrame StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredConstructorImage CanonicalConstructorResults
  NestedFrozenFields NestedParameterReading NestedTelescopeSubstitution SourceResolveSyntax ResolvedReading SourceModelExtension ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorRawResults.
Import BlockInstallation BlockPositivity OpenTyping.
Section Results.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall raw leaf name us,InductiveBlocks.stripPis(np+nf)(cv_type cv)=Some(raw,leaf)->getAppFn leaf=EConst name us->
  forall psi base ps,length ps=np->StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  forall xs,length xs=nf->
  map(interp cval env psi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))=
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))))
    (StoredLfpDatum.resultIndices datum psi c j).
Proof.
  intros c j cv np nf entry raw leaf name us strip head psi base ps count sat xs size.
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf entry)as[crest[canon[free readings]]].
  destruct(readings psi)as[paramCount[retainedCount[fields[types[reading[fieldCount rest]]]]]].
  pose proof(StoredConstructorImage.checked C M H env cval datum clause signature levels names c j cv np nf entry
    psi base ps count sat)as images.
  assert(noFree:fvarRange(cv_type cv)=0).
  { exact(FlatConstructorInstallation.hasFvar_range _(StoredConstructorReading.closed C M H datum env c j cv np nf entry)). }
  assert(noBound:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia. }
  pose proof(CanonicalConstructorResults.checked cval env psi(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np nf
    (cv_type cv)crest fields _(StoredLfpDatum.resultIndices datum psi c j)raw leaf name us
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    noFree noBound canon ltac:(rewrite names;exact reading)fieldCount strip head images xs base size)as same.
  rewrite names,(StoredConstructorImage.parameters C M H datum psi base ps _ np count)in same.
  rewrite <-same.
  assert(support:Forall(SourceResolveSyntax.R(StoredLfpDatum.frozenEnv datum))(StoredLfpDatum.resultIndices datum psi c j)).
  { pose proof(NestedFrozenFields.close_support crest(StoredLfpDatum.frozenEnv datum)
      (StoredConstructorReading.canonical_resolved C M H datum env c j cv np nf entry crest canon)(np+StoredLfpDatum.members datum)0)as all.
    fold(readAt(np+StoredLfpDatum.members datum)crest)in all;rewrite reading in all.
    pose proof(proj2(NestedParameterReading.strip_support _ _ _ _ (NestedTelescopeSubstitution.strip_mkPis fields _)
      (StoredLfpDatum.frozenEnv datum)all))as tail.
    pose proof(SourceResolveSyntax.args _ (StoredLfpDatum.frozenEnv datum)tail)as indices.
    rewrite ReplacementSpines.getAppArgs_apps in indices;exact indices. }
  apply map_ext_in;intros a member.
  exact(ResolvedReading.interp_resolved(StoredLfpDatum.frozenValues datum)cval(StoredLfpDatum.frozenEnv datum)env
    (SourceModelExtension.lookup _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (SourceModelExtension.values _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))a
    (proj1(Forall_forall _ _)support a member)psi _).
Qed.
End Results.
End StoredConstructorRawResults.
Print Assumptions StoredConstructorRawResults.checked.
