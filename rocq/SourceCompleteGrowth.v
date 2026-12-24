(** A single model for a successful declaration list and its checked prefixes.
    Preserve the actual installer readings for theorem and opaque bodies even
    though the environment only records CIThm and CIAxiom, respectively. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity BlockTail HoleAcc CoreReduction CoreKnot SourcePins
  SourceCheckDecl SourceInductiveStage SourceFoundation SourceFoundationValues NestedCompleteFoundation
  SourceStoredFoundation SourceSignedFoundation SourceCapableFoundation SourceCapableBasis SourceCapableAxioms
  SourceSignedBasis SourceBasisCoverage SourceStoredBasisTransition StoredBasisModelGrowth SourceBasisStage
  SourceModelExtension SourceFoundationValuesGrowth SourceFoundationAxiomsGrowth SourceCapableOrdinary
  SourceValues SourceTrustStage NatDefinitionStage SourceInstalledInvariant SourceInstalledResolution
  SourceReduceInvariant SourceDataInvariant SourceResolveStored SourceTrackedValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteGrowth.
Import BlockInstallation CoreReduction CoreKnot UniformBlockInstall.
Module F:=SourceFoundation.
Module I:=SourceInstalledInvariant.
Module R:=SourceInstalledResolution.
Module E:=SourceModelExtension.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Definition foundation env(model:EnvModel env)(state:SourceCapableFoundation.State C M H env model):=
  SourceStoredFoundation.foundation C M H env model
    (SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model state)).

(** Recover the extension of the very same dependent pair used for capability coverage. *)
Lemma signed_growth:forall env(model:EnvModel env)(prior:SourceSignedFoundation.State C M H env model)
  kind next(run:SourceBasisStage.check env kind=ret next),
  E.Holds env(em_cval model)next(em_cval(projT1(SourceSignedBasis.step C M H env model prior kind next run))).
Proof.
  intros env model prior kind next run.
  unfold SourceSignedBasis.step.
  generalize(StoredBasisModelGrowth.step C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run).
  generalize(SourceStoredBasisTransition.step_blocks C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run).
  destruct(SourceStoredBasisTransition.step C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run)
    as[nextModel[foundation recorded]].
  intros order growth.
  destruct(SourceBasisCoverage.step C M H env kind next
    (SourceStoredFoundation.blocks C M H env model(SourceSignedFoundation.stored C M H env model prior))run
    (SourceStoredFoundation.constructor_names C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.families C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.metadata C M H env model(SourceSignedFoundation.stored C M H env model prior)))as[names[families metadata]].
  exact growth.
Qed.
Lemma basis:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall kind next,
  SourceBasisStage.check env kind=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel)/\
    E.Holds env(em_cval model)next(em_cval nextModel).
Proof.
  intros env model prior kind next run.
  exists(projT1(SourceCapableBasis.step C M H env model prior kind next run));split.
  - constructor;exact(projT2(SourceCapableBasis.step C M H env model prior kind next run)).
  - exact(signed_growth env model(SourceCapableFoundation.signed C M H env model prior)kind next run).
Qed.

(** An erased body still has its value in the model. The lookup pins down
    which stored header has that value. *)
Definition Body env(model:EnvModel env)ci value:Prop:=
  Env_find env(ci_name ci)=Some ci /\
  forall phi rho,WellDenoted(em_cval model)env phi rho value /\
    em_cval model(ci_name ci)phi=interp(em_cval model)env phi rho value.

Lemma body_extension:forall env(model:EnvModel env)out(last:EnvModel out),
  E.Holds env(em_cval model)out(em_cval last)->forall ci value,
  Body env model ci value->Body out last ci value.
Proof.
  intros env model out last growth ci value[found reading].
  split;[exact(E.lookup _ _ _ _ growth _ _ found)|intros phi rho].
  destruct(reading phi rho)as[wd same].
  destruct(E.denotation _ _ _ _ growth value phi rho wd)as[equal valid].
  split;[exact valid|rewrite equal,(E.leaf _ _ _ _ growth _ _ found phi);exact same].
Qed.

Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.

Lemma installed:forall env(model:EnvModel env),F.Holds C M H env model->forall cv value ci next(nm:EnvModel next),
  ci_name ci=cv_name cv->checkConstantVal ops env cv=ret tt->
  SourceValues.checkValue ops env cv value=ret tt->
  E.Holds env(em_cval model)next(em_cval nm)->
  Env_find next(ci_name ci)=Some ci->
  (forall phi,em_cval nm(cv_name cv)phi=SourceValues.valueReading env model value phi)->
  Body next nm ci value.
Proof.
  intros env model old cv value ci next nm name hc hv ext found same.
  split;[exact found|intros phi rho].
  pose(calls:=fun psi=>F.pure C M H env model old psi fuel mode verified).
  destruct(SourceValues.value_typed env model r calls cv value hc hv phi rho)as[wd typed].
  destruct(E.denotation _ _ _ _ ext value phi rho wd)as[equal valid].
  split;[exact valid|rewrite name,same;unfold SourceValues.valueReading;
    transitivity (interp (em_cval model) env phi rho value);
    [apply interp_closed;exact(proj1(SourceValues.value_inv ops env cv value hv))|symmetry;exact equal]].
Qed.

(** Reuse the two concrete value installers, retaining their value equations
    together with all three components of the checker foundation. *)
Lemma thm:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall header value next,
  checkConstantVal ops env header=ret tt->SourceValues.checkThmVal ops env header value=ret next->
  exists nm:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nm)/\
    E.Holds env(em_cval model)next(em_cval nm)/\Body next nm(CIThm header)value.
Proof.
  intros env model state header value next hc hr.
  pose(old:=foundation env model state).
  pose proof(F.semantic C M H env model old)as sem.
  pose(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceValues.theorem_install env model r calls header value next hc hr)as[nm[hg hval]].
  destruct(SourceValues.theorem_run ops env header value next hr)as[hv[hout rest]].
  pose proof(E.grows _ _ _ _ hg)as growth.
  subst next;exists nm;split.
  - constructor;apply(SourceCapableOrdinary.cons C M H env model(CIThm header)nm state);[constructor|exact growth|reflexivity].
    + exact(SourceFoundationValues.header_semantic C M H env model ops header(CIThm header)nm sem eq_refl eq_refl eq_refl hc hg).
    + apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
        exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
        exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_theorem ops env header hc)].
    + eapply SourceReduceInvariant.conservative;[exact hg|exact(F.reduce C M H env model old)|].
      intros c hcn hstored;exact(SourceTrackedValues.stored_reflect env(CIThm header)ltac:(intros;discriminate)c hstored).
  - split;[exact growth|exact(installed env model old header value(CIThm header)_ nm eq_refl hc hv growth
      (Env_find_prepend_same env(CIThm header))hval)].
Qed.
Lemma opaque:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall header value next,
  SourceTrustStage.opaque ops env header value=ret next->
  exists nm:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nm)/\
    E.Holds env(em_cval model)next(em_cval nm)/\Body next nm(CIAxiom header)value.
Proof.
  intros env model state header value next hr.
  pose(old:=foundation env model state).
  pose proof(F.semantic C M H env model old)as sem.
  pose(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceTrustStage.opaque_run ops env header value next hr)as[hc[hv hh]].
  destruct(SourceValues.opaque_install env model r calls header value next hc hv)as[nm[hg hval]].
  pose proof(SourceReduceInvariant.opaque_preserves env model r calls header value next nm
    (F.reduce C M H env model old)hr hg hval)as cert.
  destruct(SourceValues.opaque_run ops env header value next hv)as[hvalue hout].
  pose proof(E.grows _ _ _ _ hg)as growth.
  subst next;exists nm;split.
  - constructor;apply(SourceCapableOrdinary.cons C M H env model(CIAxiom header)nm state);[constructor|exact growth|reflexivity].
    + exact(SourceFoundationValues.header_semantic C M H env model ops header(CIAxiom header)nm sem eq_refl eq_refl eq_refl hc hg).
    + apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
        exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
        exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_axiom ops env header hc)].
    + exact cert.
  - split;[exact growth|exact(installed env model old header value(CIAxiom header)_ nm eq_refl hc hvalue growth
      (Env_find_prepend_same env(CIAxiom header))hval)].
Qed.

Definition DeclValue env(model:EnvModel env)(d:Declaration):Prop:=
  match d with
  | DeclDefn cv value hint=>Env_find env(cv_name cv)=Some(CIDefn cv value hint)
  | DeclThm cv value=>Body env model(CIThm cv)value
  | DeclOpaque cv value=>Body env model(CIAxiom cv)value
  | _=>True
  end.
Lemma value_extension:forall env(model:EnvModel env)out(last:EnvModel out),
  E.Holds env(em_cval model)out(em_cval last)->forall d,
  DeclValue env model d->DeclValue out last d.
Proof.
  intros env model out last ext d h;destruct d;cbn[DeclValue]in *;try exact h.
  - exact(E.lookup _ _ _ _ ext _ _ h).
  - exact(body_extension env model out last ext _ _ h).
  - exact(body_extension env model out last ext _ _ h).
Qed.

Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem step:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall d next,
  SourceCheckDecl.check mode ops pins env d=ret next->
  exists nm:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nm)/\
    E.Holds env(em_cval model)next(em_cval nm)/\DeclValue next nm d.
Proof.
  intros env model old d next run;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv].
  - destruct(SourceCapableAxioms.shape ops env cv next run)as[hs|hs].
    + subst next;exists model;split;[constructor;exact old|split;[apply E.refl|constructor]].
    + destruct(SourceFoundationAxiomsGrowth.step C M H fuel mode verified env model cv next
        (foundation env model old)run)as[nm[found growth]].
      subst next;exists nm;pose proof(E.grows _ _ _ _ growth)as ext.
      split;[constructor|split;[exact ext|constructor]].
      exact(SourceCapableOrdinary.cons C M H env model(CIAxiom cv)nm old found ext eq_refl).
  - destruct(SourceFoundationValuesGrowth.definition C M H fuel mode verified env model
      (foundation env model old)pins cv value hint next run)as[nm[found growth]].
    destruct(NatDefinitionStage.run ops pins env cv value hint next run)as[hc[hh[hout rest]]].
    subst next;exists nm;pose proof(E.grows _ _ _ _ growth)as ext.
    split;[constructor|split;[exact ext|exact(Env_find_prepend_same env(CIDefn cv value hint))]].
    exact(SourceCapableOrdinary.cons C M H env model(CIDefn cv value hint)nm old found ext eq_refl).
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next run)as[hc hv].
    exact(thm env model old cv value next hc hv).
  - exact(opaque env model old cv value next run).
  - destruct(basis env model old kind next run)as[nm[state ext]].
    exists nm;split;[exact state|split;[exact ext|constructor]].
  - destruct(SourceInductiveStage.inductive_run _ _ _ _ _ run)as[[kind[hk hr]]|[hk[hparams[parts[hparts hr]]]]].
    + destruct(basis env model old kind next hr)as[nm[state ext]].
      exists nm;split;[exact state|split;[exact ext|constructor]].
    + assert(hshape:InductiveBlocks.blockShape np block=Some(InductiveBlocks.toBlockShape parts)).
      { unfold InductiveBlocks.blockParts in hparts;destruct(InductiveBlocks.blockShape np block)as[raw|]eqn:hs;
        try discriminate;inversion hparts;reflexivity. }
      destruct(checkBlock_run _ _ _ _ _ hr)as[hc[hn[q[hp ht]]]].
      destruct(NestedCompleteFoundation.model C M H env model mode fuel np block _ q next
        hshape old verified hr hp OccChoice TupleExt TreeMeta)as[nm[state ext]].
      exists nm;split;[exact state|split;[exact ext|constructor]].
  - destruct(SourceInductiveStage.quotient_run env k cv next run)as[hp[[hk hb]|[hk he]]].
    + destruct(basis env model old BasisQuot next hb)as[nm[state ext]].
      exists nm;split;[exact state|split;[exact ext|constructor]].
    + subst next;exists model;split;[constructor;exact old|split;[apply E.refl|constructor]].
Qed.

Theorem prefixes:forall ds env(model:EnvModel env)out,SourceCapableFoundation.State C M H env model->
  SourceCheckDecl.fold mode ops pins env ds=ret out->
  exists last:EnvModel out,inhabited(SourceCapableFoundation.State C M H out last)/\
    E.Holds env(em_cval model)out(em_cval last)/\
    (forall d,In d ds->DeclValue out last d)/\
    forall pre suffix,ds=pre++suffix->
    exists before(prior:EnvModel before),
      SourceCheckDecl.fold mode ops pins env pre=ret before/\
      SourceCheckDecl.fold mode ops pins before suffix=ret out/\
      inhabited(SourceCapableFoundation.State C M H before prior)/\
      E.Holds before(em_cval prior)out(em_cval last).
Proof.
  induction ds as[|d ds ih];intros env model out old run.
  - inversion run;subst out;exists model;split;[constructor;exact old|split;[apply E.refl|split]].
    + intros d member;contradiction.
    + intros [|x pre] suffix equal;[cbn[List.app]in equal;subst suffix|discriminate].
      exists env,model;split;[reflexivity|split;[reflexivity|split;[constructor;exact old|apply E.refl]]].
  - pose proof run as full;apply bind_ok in run as[mid[hd rest]].
    destruct(step env model old d mid hd)as[middle[[state][start body]]].
    destruct(ih mid middle out state rest)as[last[cap[ext[values more]]]].
    pose proof(E.trans _ _ _ _ _ _ start ext)as total.
    exists last;split;[exact cap|split;[exact total|split]].
    + intros x [same|inside].
      * subst x;exact(value_extension mid middle out last ext d body).
      * exact(values x inside).
    + intros [|x pre] suffix equal.
      * cbn[List.app]in equal;subst suffix.
        exists env,model;split;[reflexivity|split;[exact full|split;[constructor;exact old|exact total]]].
      * cbn[List.app]in equal;injection equal as head tail;subst x.
        destruct(more pre suffix tail)as[before[prior[first later]]].
        exists before,prior;split;[cbn[SourceCheckDecl.fold];rewrite hd;exact first|exact later].
Qed.
End Foundation.
End SourceCompleteGrowth.
Print Assumptions SourceCompleteGrowth.prefixes.
