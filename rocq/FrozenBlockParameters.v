(** Parameter values from the actual recursor prefix fit every constructor's
    original parameter telescope. Former comparisons run before formers
    are installed; constructor comparisons run afterwards; the prefix is
    interpreted after constructor installation. Each transition transports
    semantic readings through the actual model growth. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono FlatTeleAcc
  FormerCheckFacts AcceptedParameterFit ConstructorGroupFacts ConstructorParameterFit
  PrefixParameterValues FlatConstructorInstall SourceClaims SourceDeclaration
  ReadNameSupport ResolvedBlockValues InductiveValueTransfer EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenBlockParameters.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Theorem member_run:forall ops env p isRec env' cvs p',checkBlockInds ops env p isRec=ret(env',(cvs,p'))->
  forall j cv,nth_error cvs j=Some cv->exists ms sort,checkBlockTele ops env(InductiveBlocks.bs_nP p)ms=ret(cv,sort).
Proof.
  intros ops env p isRec env' cvs p' hc j cv hj.
  destruct(FormerCheckFacts.checkBlockInds_runs ops env p isRec env' cvs p' hc)
    as[ms[members[a[s[qs[hm[ha[hqs[hag[hcs[hp he]]]]]]]]]]].
  subst cvs;destruct j;cbn[nth_error]in hj.
  - inversion hj;subst cv;eauto.
  - rewrite nth_error_map in hj;destruct(nth_error qs j)as[[b t]|]eqn:ht;try discriminate;inversion hj;subst b.
    destruct(FormerCheckFacts.checkBlockTeles_items ops env(InductiveBlocks.bs_nP p)members qs hqs)as[hl hitems].
    destruct(hitems j cv t ht)as[mt[hmt hrun]];eauto.
Qed.
Lemma strip_resolves:forall n e fs leaf,InductiveBlocks.stripPis n e=Some(fs,leaf)->forall env,constsResolve env e=true->
  ResolvedBlockValues.FieldsResolve env fs /\ constsResolve env leaf=true.
Proof.
  induction n;intros e fs leaf hs env he;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;subst;split;[intros x hx;contradiction|exact he].
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[bs tail]|]eqn:ht;try discriminate;inversion hs;subst fs tail.
    apply andb_true_iff in he as[ha hb];destruct(IHn _ _ _ ht env hb)as[hbs htail].
    split;[intros x[<-|hx];[apply ReadNameSupport.raw;exact ha|exact(hbs x hx)]|exact htail].
Qed.
Lemma parameter_resolves:forall ops env np ms cv sort,checkBlockTele ops env np ms=ret(cv,sort)->
  ResolvedBlockValues.FieldsResolve env(FormerCheckFacts.parameters np cv).
Proof.
  intros ops env np ms cv sort hc.
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hc))))as hcheck.
  destruct(checkConstantVal_inv _ _ _ hcheck)as[_[_[_[_[_[_[hr _]]]]]]].
  exact(proj1(strip_resolves _ _ _ _ (AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hc)env hr)).
Qed.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq0:forall d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types0:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis defeq1:forall d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types1:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Theorem constructor_parameters:forall p isRec cvs p' first j former,
  checkBlockInds ops env0 p isRec=ret(env1,(cvs,p'))->nth_error cvs 0=Some first->nth_error cvs j=Some former->
  forall sourceenv name lps ni sort prop large ctor nf out sorts,
  checkSumCtor ops sourceenv env1 name lps(InductiveBlocks.bs_nP p)ni sort prop large ctor nf former=ret(out,sorts)->
  forall g pre opened,genNumParams g=InductiveBlocks.bs_nP p->prefixBinders g=Some pre->
  openPisAtFvars(genNumParams g)(cv_type first)0=Some(genParams g,opened)->
  forall base values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)ctor)
    (firstn(genNumParams g)values).
Proof.
  intros p isRec cvs p' first j former hblock hfirst hmember sourceenv name lps ni sort prop large ctor nf out sorts hctor
    g pre opened hnp hpre hopen base values hfit.
  destruct(member_run _ _ _ _ _ _ _ hblock 0 first hfirst)as[firstms[firstsort hfirstRun]].
  destruct(member_run _ _ _ _ _ _ _ hblock j former hmember)as[formerms[formersort hformerRun]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hfirstRun))))as hfirstCheck.
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hformerRun))))as hformerCheck.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hfirstCheck)as[hfirstFree hfirstBound].
  assert(hfirstFit:HoleMonotonicity.SpineFit cval2 env2 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)first)(firstn(genNumParams g)values)).
  { apply(PrefixParameterValues.parameters_fit C M H cval2 env2 phi g pre(cv_type first)
      (FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)first)
      (InductiveBlocks.mkPis(FormerCheckFacts.indices(InductiveBlocks.bs_nP p)first)(ESort firstsort))opened hpre
      ltac:(split;lia)hopen);[rewrite hnp;exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hfirstRun)|exact hfit]. }
  pose proof(EnvironmentGrowth.grows_trans growth01 growth12)as growth02.
  assert(hfirstRead:InductiveValueTransfer.FieldsEq C M H cval0 cval2 env0 env2 phi phi(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)first)).
  { exact(ResolvedBlockValues.fields_read C M H cval0 cval2 env0 env2(GrowingReading.lookup _ _ _ _ growth02)
      (GrowingReading.values _ _ _ _ growth02)phi _ (parameter_resolves _ _ _ _ _ _ hfirstRun)). }
  assert(hfirstOld:HoleMonotonicity.SpineFit cval0 env0 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)first)(firstn(genNumParams g)values)).
  { apply(InductiveValueTransfer.spineFit_transfer C M H cval0 cval2 env0 env2 phi phi _ hfirstRead _ base base(fun _=>eq_refl));exact hfirstFit. }
  pose proof(proj2(AcceptedParameterFit.block env0 model0 phi ops defeq0 types0 p isRec env1 cvs p' first hblock hfirst
    j former hmember base(firstn(genNumParams g)values))hfirstOld)as hformerOld.
  assert(hformerFit:HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)former)(firstn(genNumParams g)values)).
  { apply(InductiveValueTransfer.spineFit_transfer C M H cval0 cval1 env0 env1 phi phi _
      (ResolvedBlockValues.fields_read C M H cval0 cval1 env0 env1(GrowingReading.lookup _ _ _ _ growth01)
        (GrowingReading.values _ _ _ _ growth01)phi _ (parameter_resolves _ _ _ _ _ _ hformerRun))
      _ base base(fun _=>eq_refl));exact hformerOld. }
  destruct(SourceDeclaration.checked_scope _ _ _ hformerCheck)as[_[hff hfb]].
  apply(ConstructorParameterFit.constructor_fit env1 model1 phi ops defeq1 types1 sourceenv name lps(InductiveBlocks.bs_nP p)ni sort prop large
    ctor nf former out sorts(FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)former)
    (InductiveBlocks.mkPis(FormerCheckFacts.indices(InductiveBlocks.bs_nP p)former)(ESort formersort))
    (FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)ctor)(ConstructorGroupFacts.parameterBody(InductiveBlocks.bs_nP p)ctor)
    hctor hff hfb).
  - intros rho;destruct(types0 former hformerCheck rho)as[hw ht].
    destruct(GrowingReading.typed _ _ _ _ growth01 phi _ rho hw)as[he hw'];split;[exact hw'|rewrite he;exact ht].
  - exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hformerRun).
  - exact(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor).
  - exact hformerFit.
Qed.
End Parameters.
End FrozenBlockParameters.
Print Assumptions FrozenBlockParameters.constructor_parameters.
