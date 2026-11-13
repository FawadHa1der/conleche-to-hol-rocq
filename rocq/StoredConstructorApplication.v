(** The actually interpreted constructor, with restricted universe
    application, has its recorded injection value on every fitted payload.
    Raw declared domains transport fits to the restricted valuation; no
    global universe-support assumption on named constructor values is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading
  StoredConstructorRawFields StoredConstructorRestriction StoredDeclaredRestriction FittedSpine IndexProjectionGuard
  IndexedCtor TupleTower ContainerCtorLookup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorApplication.
Import BlockInstallation BlockPositivity OpenTyping.
Section Application.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis congruent:forall n phi psi,(forall k,phi k=psi k)->cval n phi=cval n psi.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->forall psi base ps fs,
  length ps=np->StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))(StoredLfpDatum.fields datum psi c j)fs->
  forall rho,SpineModel.apps(interp cval env psi rho(EConst(cv_name cv)(map LParam(cv_lparams cv))))(ps++fs)=
    StoredLfpDatum.injection datum psi c j fs.
Proof.
  intros c j cv np nf entry member selected psi base ps fs count satisfied payload rho.
  pose(nu:=Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv))).
  pose proof(StoredConstructorRestriction.parameters C M H env cval datum clause signature syntax c j cv np nf entry member
    psi base ps count satisfied)as restricted;fold nu in restricted.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
    psi base ps count satisfied)as[params[body[raw[leaf[paramStrip[fieldStrip fields]]]]]].
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
    nu base ps count restricted)as[params'[body'[raw'[leaf'[paramStrip'[fieldStrip' fields']]]]]].
  rewrite paramStrip in paramStrip';inversion paramStrip';subst params' body'.
  rewrite fieldStrip in fieldStrip';inversion fieldStrip';subst raw' leaf'.
  pose proof(proj2(StoredDeclaredRestriction.stripped _ _ _ _ paramStrip _
    (StoredConstructorReading.declared C M H datum env c j cv np nf entry)))as bodyDeclared.
  pose proof(proj1(StoredDeclaredRestriction.stripped _ _ _ _ fieldStrip _ bodyDeclared))as rawDeclared.
  assert(rawFit:HoleMonotonicity.SpineFit cval env nu(HoleMonotonicity.consList ps base)raw fs).
  { apply(StoredDeclaredRestriction.spine cval env congruent(cv_lparams cv)raw rawDeclared psi _ fs);apply fields;exact payload. }
  pose proof(proj1(fields' fs)rawFit)as frozenFit.
  assert(bounded:c<StoredLfpDatum.width datum)by(exact(Nat.lt_le_trans _ _ _ member(StoredLfpDatum.members_first C M H datum cval clause))).
  pose(resultValues:=map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)nu
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum nu(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum nu(HoleMonotonicity.consList ps base)))))(StoredLfpDatum.resultIndices datum nu c j)).
  pose proof(StoredLfpDatum.result_indices_fit C M H datum cval clause nu _ restricted c bounded j selected fs frozenFit)as resultFit;
    fold resultValues in resultFit.
  pose(index:=TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum c nu)resultValues).
  assert(indexMember:P.mem C index(StoredLfpDatum.indices C M H datum nu(HoleMonotonicity.consList ps base)c)).
  { apply(TupleTowers.towerSet_members C M H);exists resultValues;split;[apply(TupleTowers.fitsS_fields C M H);exact resultFit|reflexivity]. }
  assert(fitted:StoredLfpDatum.Fits C M H datum nu(HoleMonotonicity.consList ps base)
    (StoredLfpDatum.carrier C M H datum nu(HoleMonotonicity.consList ps base))index c j fs).
  { split;[exact selected|split;[exact frozenFit|]].
    apply(proj1(IndexProjectionGuard.equation C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)nu
      (StoredLfpDatum.indexLevel datum c nu)(HoleMonotonicity.consList ps base)(StoredLfpDatum.indexFields datum c nu)
      (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum nu(HoleMonotonicity.consList ps base)
        (StoredLfpDatum.carrier C M H datum nu(HoleMonotonicity.consList ps base))))(StoredLfpDatum.resultIndices datum nu c j)index
      (proj2(StoredLfpDatum.indices_graded C M H datum cval clause nu _ restricted c bounded))resultFit indexMember));reflexivity. }
  assert(parameterFit:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)nu base
    (StoredLfpDatum.params datum nu)ps).
  { apply FittedSpine.fixed;[rewrite(StoredConstructorRestriction.count C M H env datum c j cv np nf entry nu);exact count|exact restricted]. }
  pose proof(StoredLfpDatum.constructor_value C M H datum cval clause c bounded j nu base ps fs index parameterFit indexMember fitted)as value.
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(ContainerCtorLookup.found_name env _ _ lookup)as named;change(cv_name cv=StoredLfpDatum.constructorName datum c j)in named.
  cbn[interp];rewrite named,lookup;change(SpineModel.apps(cval(StoredLfpDatum.constructorName datum c j)nu)(ps++fs)=StoredLfpDatum.injection datum psi c j fs).
  transitivity(StoredLfpDatum.injection datum nu c j fs);[exact value|].
  pose proof(StoredConstructorRestriction.sort C M H env cval datum syntax c j cv np nf entry member psi)as sort;fold nu in sort.
  destruct(StoredLfpDatum.level datum psi)eqn:zero.
  - rewrite(StoredLfpDatum.injection_zero C M H datum cval clause nu sort),
      (StoredLfpDatum.injection_zero C M H datum cval clause psi zero);reflexivity.
  - apply(StoredLfpDatum.injection_level_independent C M H datum cval clause);[rewrite sort;discriminate|rewrite zero;discriminate].
Qed.
End Application.
End StoredConstructorApplication.
Print Assumptions StoredConstructorApplication.checked.
