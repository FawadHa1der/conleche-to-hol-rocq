(** Actual source singleton guards determine a constructed stored payload.
    Raw fits and raw result-index values transfer through the installed
    constructor model; no injectivity of Prop payload encoding is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  SourceClaims SourceModelExtension HoleMono FormerCheckFacts ConstructorGroupFacts CtorCheckFacts
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading
  StoredConstructorRawFields StoredConstructorRawResults StoredFittedProjection SourceRawSingletonFields
  NestedParameterReading SourceResolveSyntax ResolvedSpine IndexedSingletonFields AcceptedMinorReadings.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCheckedSingletonFields.
Import BlockInstallation BlockPositivity.
Section Singleton.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(oldenv:Env)(old:EnvModel oldenv)(env:Env)(cval:Name->(Name->nat)->V)
  (extension:SourceModelExtension.Holds oldenv(em_cval old)env cval)(ops:CheckerOps)(datum:StoredLfpDatum.Data V).
Hypothesis infer:forall psi d e ty,opInfer ops oldenv d e=ret ty->SourceClaims.Full oldenv old psi d e ty.
Hypothesis sort:forall psi d e u,opEnsureSort ops oldenv d e=ret u->SourceClaims.Red oldenv old psi d e(ESort u).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem unique:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall env0 name lps ni s prop former out sorts,
  checkSumCtor ops env0 oldenv name lps np ni s prop true cv nf former=ret(out,sorts)->
  c<StoredLfpDatum.width datum->forall psi base ps,Level_eval psi s=0->length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  HoleMonotonicity.SpineFit(em_cval old)oldenv psi base(FormerCheckFacts.parameters np cv)ps->
  forall t xs ys,P.mem C t(StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base)c)->
  StoredLfpDatum.Fits C M H datum psi(HoleMonotonicity.consList ps base)
    (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))t c j xs->
  StoredLfpDatum.Fits C M H datum psi(HoleMonotonicity.consList ps base)
    (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))t c j ys->xs=ys.
Proof.
  intros c j cv np nf entry env0 name lps ni s prop former out sorts checked bounded psi base ps zero count parameters paramFit t xs ys index xFit yFit.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry psi base ps count parameters)
    as[pds[body[raw[leaf[paramStrip[fieldStrip fitted]]]]]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as params.
  rewrite paramStrip in params;inversion params;subst pds.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)
    as[returned[typed[ds[result[pfvs[ptail[tfvs[ttail[fvs[rest[strip[head more]]]]]]]]]]]].
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ strip)as[params'[body'[raw'[paramAgain fieldsAgain]]]].
  rewrite paramStrip in paramAgain;inversion paramAgain;subst params' body'.
  rewrite fieldStrip in fieldsAgain;inversion fieldsAgain;subst raw' result.
  pose proof(proj2(fitted xs)(proj1(proj2 xFit)))as rawX.
  pose proof(proj2(fitted ys)(proj1(proj2 yFit)))as rawY.
  assert(xCount:length xs=nf).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env psi _ _ _ rawX)as len.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ fieldStrip))in len;exact len. }
  assert(yCount:length ys=nf).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env psi _ _ _ rawY)as len.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ fieldStrip))in len;exact len. }
  assert(currentIndices:map(interp cval env psi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))=
    map(interp cval env psi(HoleMonotonicity.consList ys(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
  { pose proof(StoredConstructorRawResults.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
      ds leaf name(map LParam lps)strip head psi base ps count parameters xs xCount)as rx.
    pose proof(StoredConstructorRawResults.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
      ds leaf name(map LParam lps)strip head psi base ps count parameters ys yCount)as ry.
    pose proof(StoredFittedProjection.checked C M H datum cval clause psi _ parameters c t j xs bounded index xFit)as px.
    pose proof(StoredFittedProjection.checked C M H datum cval clause psi _ parameters c t j ys bounded index yFit)as py.
    exact(eq_trans rx(eq_trans px(eq_trans(eq_sym py)(eq_sym ry)))). }
  destruct(checkConstantVal_inv _ _ _ typed)as[_[_[_[_[_[_[support _]]]]]]].
  destruct(NestedParameterReading.strip_support _ _ _ _ paramStrip oldenv support)as[paramSupport bodySupport].
  destruct(NestedParameterReading.strip_support _ _ _ _ fieldStrip oldenv bodySupport)as[rawSupport resultSupport].
  assert(indexSupport:Forall(fun e=>constsResolve oldenv e=true)(skipn np(getAppArgs leaf))).
  { apply Forall_forall;intros a inside;apply(proj1(Forall_forall _ _)(SourceResolveSyntax.args leaf oldenv resultSupport)a).
    rewrite <-(firstn_skipn np(getAppArgs leaf));apply in_or_app;right;exact inside. }
  apply(SourceRawSingletonFields.unique C M H oldenv old ops infer sort env0 name lps np ni s prop cv nf former out sorts checked
    _ body raw leaf paramStrip fieldStrip psi base ps zero paramFit xs ys).
  - exact(proj1(ResolvedSpine.fits oldenv(em_cval old)env cval extension raw rawSupport psi _ xs)rawX).
  - exact(proj1(ResolvedSpine.fits oldenv(em_cval old)env cval extension raw rawSupport psi _ ys)rawY).
  - transitivity(map(interp cval env psi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
    + symmetry;exact(ResolvedSpine.values oldenv(em_cval old)env cval extension _ indexSupport psi _).
    + transitivity(map(interp cval env psi(HoleMonotonicity.consList ys(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
      * exact currentIndices.
      * exact(ResolvedSpine.values oldenv(em_cval old)env cval extension _ indexSupport psi _).
Qed.
End Singleton.
End StoredCheckedSingletonFields.
Print Assumptions StoredCheckedSingletonFields.unique.
