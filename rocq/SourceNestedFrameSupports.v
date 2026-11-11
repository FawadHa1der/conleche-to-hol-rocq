(** The nested frame case of semantic positivity induction. Executed
    parameter inference, actual N2 checks and stored constructor readings
    turn the recursive telescope induction results into comparison of the
    recorded least fixed points. No stored monotonicity field is assumed.
    Tuple extensionality and classical tree metatheory remain explicit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono FlatPosMono FlatTeleAcc LevelCompare
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings SourceFramedReading
  CoreReduction CoreKnot ParameterContextBridge NestedPosDeriv NestedSubstitutionReading NestedHoleRelation
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredNestedContext StoredNestedBindings StoredGroupConstructors
  StoredPreservingContainerN2 StoredMixedGroup StoredGroupMonotoneFrame TelescopeAgreement
  SourceStoredNestedCrest SourceNestedConstructorTransfer SourceNestedFrameParameters NestedMonoMotive
  HoleAcc FlatPosAcc NestedComparableRelation NestedHolePositions NestedAccRows SourceNestedConstructorAccess
  NestedFiniteConstructorSupports StoredJointSupport TelescopeMaskedBounds FieldWalkFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFrameSupports.
Import BlockInstallation BlockPositivity OpenTyping CoreReduction CoreKnot.
Section Comparison.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation ops:=(opsAt mode fuel).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Variables(vars:list Expr)(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(cs:list(ConstantVal*nat))(lps:list Name).
Hypothesis depth:length vars=hiAt ctx(length prog).
Hypothesis group:StoredContainerGroup.Facts ctx datum(length vars)us ds grp.
Hypothesis container:exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries).
Hypothesis collected:NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs.
Hypothesis unique:NoDup lps.
Hypothesis arity:length us=length lps.
Hypothesis counts:forall psi,length(StoredLfpDatum.params datum psi)=length ds.
Hypothesis common:forall m,m<StoredLfpDatum.members datum->exists cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps.
Hypothesis row_levels:forall cv nf,In(cv,nf)cs->cv_lparams cv=lps.
Hypothesis bound:SourceOpenBindings.Bound vars.
Hypothesis frames:Forall(SourceFrame.Frame(length vars))ds.
Hypothesis known:Forall(SourceVariableBindings.Known vars)ds.
Hypothesis head_run:exists out,opInfer ops env(length vars)(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out.
Local Abbreviation next:=(rev(NestedPositivity.grpNews us ds(length vars)grp)++prog).
Local Abbreviation psi:=(UniverseCompare.substFn phi lps us).
Local Abbreviation parameters:=(fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho).
Hypothesis rows:NestedAccRows.Rows C M H env model phi ops ctx(StoredLfpDatum.level datum psi)next(length vars+length grp)us ds(map fst grp)(NestedPositivity.grpHoles(length vars)grp)cs.
Lemma parameters_checked:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))ds.
Proof.
  intros rho sat;destruct head_run as[out run].
  exact(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause signature syntax
    infer_calls defeq_calls eager_calls vars us ds grp lps fuel out group common counts frames known run rho sat).
Qed.
Lemma domains:forall r,FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r->forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (parameters rho)(parameters rho')(StoredLfpDatum.indexFields datum m psi).
Proof.
  intros r frame rho rho' related m member.
  destruct(StoredPreservingContainerN2.group C M H env ctx cval datum clause syntax readings metadata lookup
    (length vars)us ds grp(length vars)group container frames)as[other[other_common domains]].
  assert(equal:other=lps).
  { destruct(common m member)as[cv[caps[found levels]]].
    destruct(other_common m member)as[cv'[caps'[found' levels']]].
    rewrite found in found';inversion found';subst cv' caps';congruence. }
  subst other;apply(domains phi m member rho rho');pose proof(proj1 frame rho rho' related)as agree;
    rewrite <-depth in agree;exact agree.
Qed.
Theorem supported:forall r,
  FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r->
  NestedMonoMotive.Satisfied env model phi vars r->
  (StoredLfpDatum.level datum psi<>0->HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx prog(length vars))r)->
  NestedComparableRelation.Symmetric r->NestedComparableRelation.LeftReflexive r->
  exists A,(forall rho,HoleAccessibility.SmallAt C M(StoredLfpDatum.level datum psi)(A rho))/\
    (forall rho rho',NestedFiniteConstructorSupports.Same ctx prog rho rho'->A rho=A rho')/\
    StoredJointSupport.Raw C M H ctx datum prog us ds grp psi parameters
      (NestedFiniteConstructorSupports.Valid r)r A.
Proof.
  intros r inherited satisfied free symmetric left.
  apply(NestedFiniteConstructorSupports.collect C M H ctx datum prog us ds grp psi parameters r).
  intros c j member ctor.
  destruct(StoredGroupConstructors.selected C M H env ctx datum readings metadata(length vars)us ds grp cs group collected
    c member j ctor)as[cv[nf[belongs stored]]].
  destruct(rows cv nf belongs)as[nodup[crest[ty[u[kinds[fields[res[trees[run[inferred[sorted[deriv[unused[reshead[guard access]]]]]]]]]]]]]]].
  pose proof(row_levels cv nf belongs)as levels.
  pose proof(SourceNestedConstructorAccess.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    (infer_calls fuel)sort normal vars prog us ds grp lps depth group bound frames known
    ltac:(symmetry;apply counts)parameters_checked r inherited satisfied free symmetric left
    c j cv nf crest ty u kinds fields res trees member ctor stored levels unique arity run inferred sorted deriv
    ltac:(unfold ConstructorFieldWalk.U4;rewrite unused;reflexivity)guard access)as supports.
  unfold NestedFiniteConstructorSupports.FrameCtor;rewrite <-depth;exact supports.
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Theorem accessible:forall r,
  FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r->
  NestedMonoMotive.Satisfied env model phi vars r->
  (StoredLfpDatum.level datum psi<>0->HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx prog(length vars))r)->
  NestedComparableRelation.Symmetric r->NestedComparableRelation.LeftReflexive r->
  exists A,(forall rho,HoleAccessibility.SmallAt C M(StoredLfpDatum.level datum psi)(A rho))/\
    (forall rho rho',NestedFiniteConstructorSupports.Same ctx prog rho rho'->A rho=A rho')/\
    forall rho rho0,r rho rho0->forall c,c<StoredLfpDatum.members datum->forall t,
      P.mem C t(StoredLfpDatum.indices C M H datum psi(parameters rho)c)->forall x,
      P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho)c)t)->
      exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(A rho)/\
        (forall b,P.mem C b B->HoleAccessibility.Adm(NestedHolePositions.Q ctx prog(length vars))(g b)/\
          HoleAccessibility.Holds C M H rho(g b))/\
        forall rho',r rho rho'->(forall b,P.mem C b B->HoleAccessibility.Holds C M H rho'(g b))->
          P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho')c)t).
Proof.
  intros r inherited satisfied free symmetric left.
  destruct(supported r inherited satisfied free symmetric left)as[A[small[invariant raw]]].
  exists(fun rho=>Accessibility.accPaths C M(A rho));split.
  - intros rho positive;apply(Accessibility.accPaths_mem C M H);[exact positive|apply small;exact positive].
  - split;[intros rho rho' agree;rewrite(invariant rho rho' agree);reflexivity|].
    intros rho rho0 related c member t index x belongs.
    assert(params:forall rho,NestedFiniteConstructorSupports.Valid r rho->
      StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)).
    { intros a[b rel];exact(proj1(parameters_checked a(proj1(satisfied a b rel)))). }
    destruct(StoredJointSupport.carrier C M H env ctx cval datum clause syntax lookup
      prog us ds grp psi parameters(NestedFiniteConstructorSupports.Valid r)r A
      (StoredConstructorReading.names C M H datum env readings)ltac:(rewrite <-depth;exact group)
      ltac:(symmetry;apply counts)(domains r inherited)TupleExt TreeMeta OccChoice params raw
      rho(ex_intro _ rho0 related)c member t index x belongs)as[B[g[bounded[items keep]]]].
    exists B,g;split;[exact bounded|split;[rewrite <-depth in items;exact items|]].
    intros rho' rel held;apply(keep rho' rel);[exists rho;exact(symmetric rho rho' rel)|exact held].
Qed.
End Comparison.
End SourceNestedFrameSupports.
Print Assumptions SourceNestedFrameSupports.supported.

Print Assumptions SourceNestedFrameSupports.accessible.
