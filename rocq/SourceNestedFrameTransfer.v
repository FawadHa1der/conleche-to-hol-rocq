(** Transfer of the actual stored constructor fit across a reached frame.
    The executed recursive telescope derivation transports every field;
    the source result guards preserve the stored result indices. The
    lower parameter valuation and both candidate tuples are arbitrary. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono FlatPosMono FlatTeleAcc LevelCompare
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings SourceFramedReading
  CoreReduction CoreKnot ParameterContextBridge NestedPosDeriv NestedSubstitutionReading NestedHoleRelation
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredNestedContext StoredNestedBindings StoredGroupConstructors
  StoredPreservingContainerN2 StoredGroupMonotoneFrame TelescopeAgreement StoredParameterBase StoredIndexDomainBase
  SourceStoredNestedCrest SourceNestedConstructorTransfer SourceNestedFrameParameters NestedMonoMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFrameTransfer.
Import BlockInstallation BlockPositivity OpenTyping CoreReduction CoreKnot.
Section Transfer.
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
Hypothesis rows:NestedMonoMotive.Rows env model phi ops ctx next(length vars+length grp)us ds(map fst grp)(NestedPositivity.grpHoles(length vars)grp)cs.
Local Abbreviation psi:=(UniverseCompare.substFn phi lps us).
Variable base:(nat->V)->nat->V.
Local Abbreviation original:=(fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho).
Local Abbreviation parameters:=(fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)(base rho)).
Lemma parameters_checked:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))ds.
Proof.
  intros rho sat;destruct head_run as[out run].
  destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause signature syntax
    infer_calls defeq_calls eager_calls vars us ds grp lps fuel out group common counts frames known run rho sat)as[fitted arguments].
  split;[|exact arguments].
  destruct grp as[|[name ty]rest];[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ group eq_refl)|].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group(name,ty)(or_introl eq_refl))as[m[member named]].
  apply(StoredParameterBase.rebase C M H env cval datum clause signature syntax m psi _ rho(base rho)member);[|exact fitted].
  unfold NestedSubstitutionReading.readValues;rewrite length_map;exact(eq_sym(counts psi)).
Qed.
Lemma domains:forall r,FlatPositivityMono.HoleFrame ctx prog(length vars)r->forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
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
  subst other.
  assert(count:forall a,length(NestedSubstitutionReading.readValues cval env phi(length vars)a ds)=length(StoredLfpDatum.params datum psi)).
  { intro a;unfold NestedSubstitutionReading.readValues;rewrite length_map;exact(eq_sym(counts psi)). }
  eapply(StoredIndexDomainBase.trans C M H _ _ _ _ _ (original rho)).
  - exact(StoredIndexDomainBase.rebase C M H env cval datum clause syntax m psi _ (base rho)rho member(count rho)).
  - eapply(StoredIndexDomainBase.trans C M H _ _ _ _ _ (original rho')).
    + apply(domains phi m member rho rho');pose proof(proj1 frame rho rho' related)as agree;
        rewrite <-depth in agree;exact agree.
    + exact(StoredIndexDomainBase.rebase C M H env cval datum clause syntax m psi _ rho'(base rho')member(count rho')).
Qed.
Theorem constructor:forall r,FlatPositivityMono.HoleFrame ctx prog(length vars)r->
  NestedMonoMotive.Satisfied env model phi vars r->forall small large,
  (forall rho rho',r rho rho'->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho))(small rho rho') /\
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho'))(large rho rho'))->
  (forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(parameters rho)m)(small rho rho' m)(large rho rho' m))->
  forall rho rho',r rho rho'->forall c,c<StoredLfpDatum.members datum->forall t j xs,
    StoredLfpDatum.Fits C M H datum psi(parameters rho)(small rho rho')t c j xs->
    StoredLfpDatum.Fits C M H datum psi(parameters rho')(large rho rho')t c j xs.
Proof.
  intros r inherited satisfied small large typed order rho rho' related c member t j xs fit.
  pose proof(StoredConstructorReading.names C M H datum env readings)as names.
  assert(count:length ds=length(StoredLfpDatum.params datum psi))by(symmetry;exact(counts psi)).
  pose proof(domains r inherited)as index_domains.
  set(extended:=StoredGroupMonotoneFrame.Rel C M H datum grp psi parameters r small large).
  assert(newframe:FlatPositivityMono.HoleFrame ctx next(length vars+length grp)extended).
  { unfold next;rewrite depth;apply(StoredGroupMonotoneFrame.frame C M H env ctx cval datum clause syntax lookup
      prog us ds grp psi parameters r small large names);[rewrite <-depth;exact group|exact count|rewrite <-depth;exact inherited|exact typed|exact index_domains|exact order]. }
  destruct(satisfied rho rho' related)as[old old'];destruct(parameters_checked rho old)as[sat args];
    destruct(parameters_checked rho' old')as[sat' args'].
  destruct(StoredGroupConstructors.selected C M H env ctx datum readings metadata(length vars)us ds grp cs group collected
    c member j(proj1 fit))as[cv[nf[belongs stored]]].
  destruct(rows cv nf belongs)as[nodup[crest[ty[u[kinds[fields[res[trees[crest_run[inferred[sorted[deriv[unused[reshead[guard monotone]]]]]]]]]]]]]]].
  pose proof(row_levels cv nf belongs)as levels.
  destruct(StoredNestedBindings.crest C M H env cval ctx datum syntax lookup vars us ds grp c j cv(length ds)nf crest
    group stored bound frames known crest_run)as[bindings[crest_frame crest_known]].
  pose proof(SourceStoredNestedCrest.framed C M H env model phi ops ctx datum syntax lookup
    (infer_calls fuel)sort vars us ds grp c j cv(length ds)nf crest ty u group stored bound frames known crest_run inferred sorted)as crest_type.
  assert(new_sat:NestedMonoMotive.Satisfied env model phi(vars++NestedPositivity.grpHoles(length vars)grp)extended).
  { intros a b[from[to[rel[-> ->]]]].
    destruct(satisfied from to rel)as[before after].
    destruct(parameters_checked from before)as[pfrom afrom];destruct(parameters_checked to after)as[pto ato].
    split.
    - pose proof(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
        vars us ds grp c j cv(length ds)nf group stored eq_refl frames phi from(base from)(small from to)
        before ltac:(intros a ha;exact(proj1(Forall_forall _ _)afrom a ha)))as ready.
      rewrite levels in ready;apply ready;[exact pfrom|exact(proj1(typed from to rel))].
    - pose proof(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
        vars us ds grp c j cv(length ds)nf group stored eq_refl frames phi to(base to)(large from to)
        after ltac:(intros a ha;exact(proj1(Forall_forall _ _)ato a ha)))as ready.
      rewrite levels in ready;apply ready;[exact pto|exact(proj2(typed from to rel))]. }
  assert(tele:HoleMonotonicity.TeleMonoOn cval env phi extended(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)).
  { apply(monotone(vars++NestedPositivity.grpHoles(length vars)grp));[rewrite length_app,StoredNestedContext.holes_length;reflexivity|exact bindings|exact crest_known| |exact newframe|exact crest_type|exact new_sat].
    unfold next,hiAt;rewrite length_app,length_rev;unfold NestedPositivity.grpNews;rewrite length_map;unfold hiAt in depth;lia. }
  pose proof(SourceNestedConstructorTransfer.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    (infer_calls fuel)sort normal vars us ds grp c j cv(length ds)nf crest ty u next kinds fields res trees group member stored bound frames known
    ltac:(rewrite levels;exact unique)ltac:(rewrite levels;exact arity)eq_refl crest_run inferred sorted deriv guard extended tele
    ltac:(change(HoleMonotonicity.AgreesOff extended(HoleMonotonicity.closedHoles(length vars+length grp)(ctxNumParams ctx)(length vars+length grp)));
      replace(length vars+length grp)with(hiAt ctx(length next))at 2 by(unfold next,hiAt;rewrite length_app,length_rev;unfold NestedPositivity.grpNews;rewrite length_map;unfold hiAt in depth;lia);exact(proj1 newframe))
    rho rho'(base rho)(base rho')(small rho rho')(large rho rho')old old'
    ltac:(intros a ha;exact(proj1(Forall_forall _ _)args a ha))
    ltac:(intros a ha;exact(proj1(Forall_forall _ _)args' a ha)))as transfer.
  rewrite levels in transfer.
  apply(transfer sat sat');[exact(proj1(typed rho rho' related))|exact(proj2(typed rho rho' related))| |exact fit].
  exists rho,rho';split;[exact related|split;reflexivity].
Qed.
End Transfer.
End SourceNestedFrameTransfer.
Print Assumptions SourceNestedFrameTransfer.constructor.
