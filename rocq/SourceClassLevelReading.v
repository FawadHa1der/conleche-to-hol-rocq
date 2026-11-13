(** Canonical returned-class readings respect pointwise universe
    assignments. Frame equality follows from actual argument readings;
    no equality of Name-indexed valuation functions is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor HoleMono SourceTargetClasses SourceCanonicalClasses
  SourceClassPoint StoredLfpDatum StoredClassFamily StoredLevelSyntax StoredUniverseReading StoredUniverseCarrier.
Unset Implicit Arguments.
Module SourceClassLevelReading.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)(base:nat->V).
Hypothesis values:forall n phi psi,(forall k,phi k=psi k)->cval n phi=cval n psi.
Variables(phi psi:Name->nat).
Hypothesis equal:forall n,phi n=psi n.
Theorem levels:forall c n,SourceCanonicalClasses.levels env rows phi c n=SourceCanonicalClasses.levels env rows psi c n.
Proof.
  intros c n;unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels.
  destruct(majorMember(SourceTargetClasses.major rows c));[exact(equal n)|].
  unfold UniverseCompare.substFn;apply UniverseCompare.Level_eval_congr;exact equal.
Qed.
Theorem frame:forall xs c,SourceCanonicalClasses.frame C M H cval env p rows phi base xs c=
  SourceCanonicalClasses.frame C M H cval env p rows psi base xs c.
Proof.
  intros xs c;unfold SourceCanonicalClasses.frame,SourceTargetClasses.frame.
  destruct(majorMember(SourceTargetClasses.major rows c));[reflexivity|].
  unfold SourceTargetClasses.keyValues;f_equal;apply map_ext;intro e.
  exact(interp_phi_congr cval values env phi psi _ _ equal).
Qed.
Lemma spine:forall fs rho xs,HoleMonotonicity.SpineFit cval env phi rho fs xs<->HoleMonotonicity.SpineFit cval env psi rho fs xs.
Proof.
  induction fs;intros rho[|x xs];cbn[HoleMonotonicity.SpineFit];try tauto.
  rewrite(interp_phi_congr cval values env phi psi a rho equal),IHfs;reflexivity.
Qed.
Hypothesis ownSyntax:StoredLevelSyntax.Holds own.
Local Lemma ownValues:forall n phi psi,(forall k,phi k=psi k)->StoredLfpDatum.frozenValues own n phi=StoredLfpDatum.frozenValues own n psi.
Proof. intros n a b same;exact(StoredLevelSyntax.frozen_values own a b(ownSyntax a b same)n). Qed.
Theorem guard:forall xs c,SourceCanonicalClasses.guard C M H own cval env p rows phi base xs c<->
  SourceCanonicalClasses.guard C M H own cval env p rows psi base xs c.
Proof.
  intros xs c;unfold SourceCanonicalClasses.guard,SourceTargetClasses.guard.
  destruct(majorMember(SourceTargetClasses.major rows c));[|apply spine].
  pose proof(StoredLevelSyntax.parameters own phi psi(ownSyntax phi psi equal))as parameters.
  pose proof(StoredUniverseReading.spine C M H own ownValues phi psi equal
    (StoredLfpDatum.params own psi)base(firstn(InductiveBlocks.bs_nP p)xs))as frozen.
  split;intros[parametersFit prefixFit];split.
  - rewrite parameters in parametersFit;exact(proj1 frozen parametersFit).
  - exact(proj1(spine _ base xs)prefixFit).
  - rewrite parameters;exact(proj2 frozen parametersFit).
  - exact(proj2(spine _ base xs)prefixFit).
Qed.
Variable c:nat.
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows c).
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Local Lemma frozenValues:forall n phi psi,(forall k,phi k=psi k)->
  StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi.
Proof. intros n a b same;exact(StoredLevelSyntax.frozen_values datum a b(syntax a b same)n). Qed.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Theorem point:forall is,SourceClassPoint.point C M own blocks env p rows phi c is=
  SourceClassPoint.point C M own blocks env p rows psi c is.
Proof.
  intro is;unfold SourceClassPoint.point.
  rewrite(StoredLevelSyntax.index_level datum _ _(syntax _ _(levels c)));reflexivity.
Qed.
Theorem injection:forall j fs,SourceCanonicalClasses.injection own blocks env p rows phi c j fs=
  SourceCanonicalClasses.injection own blocks env p rows psi c j fs.
Proof.
  intros j fs;apply(StoredUniverseCarrier.injection C M H datum cval clause syntax _ _(levels c)).
Qed.
Theorem indices:forall xs,SourceCanonicalClasses.indices C M H own blocks cval env p rows phi base xs c=
  SourceCanonicalClasses.indices C M H own blocks cval env p rows psi base xs c.
Proof.
  intro xs;unfold SourceCanonicalClasses.indices,SourceTargetClasses.indices,StoredClassFamily.indices.
  change((if P.decide M(SourceCanonicalClasses.guard C M H own cval env p rows phi base xs c)then
    StoredLfpDatum.indices C M H datum(SourceCanonicalClasses.levels env rows phi c)
      (SourceCanonicalClasses.frame C M H cval env p rows phi base xs c)(SourceCanonicalClasses.member own blocks env p rows c)
    else P.empty C M)=
    (if P.decide M(SourceCanonicalClasses.guard C M H own cval env p rows psi base xs c)then
    StoredLfpDatum.indices C M H datum(SourceCanonicalClasses.levels env rows psi c)
      (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c)(SourceCanonicalClasses.member own blocks env p rows c)
    else P.empty C M)).
  destruct(P.decide M(SourceCanonicalClasses.guard C M H own cval env p rows phi base xs c))as[fit|unfit];
    destruct(P.decide M(SourceCanonicalClasses.guard C M H own cval env p rows psi base xs c))as[fit'|unfit'];
    try reflexivity.
  - rewrite(frame xs c);apply(StoredUniverseReading.indices C M H datum syntax frozenValues _ _(levels c)).
  - exfalso;apply unfit';exact(proj1(guard xs c)fit).
  - exfalso;apply unfit;exact(proj2(guard xs c)fit').
Qed.
Hypothesis bounded:SourceCanonicalClasses.member own blocks env p rows c<StoredLfpDatum.width datum.
Variable xs:list V.
Hypothesis parameters:StoredLfpDatum.ParameterSat C M H datum(SourceCanonicalClasses.levels env rows phi c)
  (SourceCanonicalClasses.frame C M H cval env p rows phi base xs c).
Hypothesis parameters':StoredLfpDatum.ParameterSat C M H datum(SourceCanonicalClasses.levels env rows psi c)
  (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c).
Theorem carrier:SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base xs c=
  SourceCanonicalClasses.carrier C M H own blocks cval env p rows psi base xs c.
Proof.
  unfold SourceCanonicalClasses.carrier,SourceTargetClasses.carrier,StoredClassFamily.carrier.
  change(StoredLfpDatum.carrier C M H datum(SourceCanonicalClasses.levels env rows phi c)
    (SourceCanonicalClasses.frame C M H cval env p rows phi base xs c)(SourceCanonicalClasses.member own blocks env p rows c)=
    StoredLfpDatum.carrier C M H datum(SourceCanonicalClasses.levels env rows psi c)
      (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c)(SourceCanonicalClasses.member own blocks env p rows c)).
  rewrite(frame xs c);apply(StoredUniverseCarrier.carrier C M H datum cval clause syntax frozenValues _ _(levels c));
    [rewrite <-(frame xs c);exact parameters|exact parameters'|exact bounded].
Qed.
Theorem fitted:forall t j fs,SourceCanonicalClasses.fitted C M H own blocks cval env p rows phi base xs c t j fs<->
  SourceCanonicalClasses.fitted C M H own blocks cval env p rows psi base xs c t j fs.
Proof.
  intros t j fs;unfold SourceCanonicalClasses.fitted,SourceTargetClasses.fitted,StoredClassFamily.fitted,StoredClassFamily.fits.
  change(StoredLfpDatum.Fits C M H datum(SourceCanonicalClasses.levels env rows phi c)
    (SourceCanonicalClasses.frame C M H cval env p rows phi base xs c)
    (StoredLfpDatum.carrier C M H datum(SourceCanonicalClasses.levels env rows phi c)
      (SourceCanonicalClasses.frame C M H cval env p rows phi base xs c))t(SourceCanonicalClasses.member own blocks env p rows c)j fs<->
    StoredLfpDatum.Fits C M H datum(SourceCanonicalClasses.levels env rows psi c)
    (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c)
    (StoredLfpDatum.carrier C M H datum(SourceCanonicalClasses.levels env rows psi c)
      (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c))t(SourceCanonicalClasses.member own blocks env p rows c)j fs).
  rewrite(frame xs c);apply(StoredUniverseCarrier.fitted C M H datum cval clause syntax frozenValues _ _(levels c));
    [rewrite <-(frame xs c);exact parameters|exact parameters'].
Qed.
End Reading.
End SourceClassLevelReading.
Print Assumptions SourceClassLevelReading.frame.
Print Assumptions SourceClassLevelReading.guard.
Print Assumptions SourceClassLevelReading.injection.
Print Assumptions SourceClassLevelReading.indices.
Print Assumptions SourceClassLevelReading.carrier.
Print Assumptions SourceClassLevelReading.fitted.
