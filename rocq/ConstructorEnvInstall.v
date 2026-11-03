(** Install the actual parameter-curried LFP constructor as a named
    constant in EnvModel. The remaining uniform premises are source
    checker typing/universe facts and the already installed former values;
    no constructor membership or resulting EnvModel is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame
  FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorCheckFacts FlatConstructorInstall
  CurriedConstructorInstall CurriedValueTransfer FormerReplacementReading ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorEnvironmentInstallation.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Install.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Variables(p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr)
  (env0:Env)(cv:ConstantVal)(nf:nat)(cvTa:ConstantVal)(c:Name)(m j:nat)(prop large:bool)
  (cv':ConstantVal)(sorts:list Level)(out:list NestFieldKind*Expr)(d:FlatBlockAccessibility.CtorDatum)(pds:list Expr)(body:Expr).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis levels:cv_lparams cv=ctxLps ctx.
Hypothesis member:InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m.
Hypothesis datum:nth_error(data m)j=Some d.
Hypothesis constructor_run:checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large cv nf cvTa=ret(cv',sorts).
Hypothesis matches:ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)out d.
Hypothesis parameters:InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body).
Hypothesis type_reading:forall phi rho,WellDenoted cval env phi rho(cv_type cv) /\ IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis whnf_reading:forall phi,WhnfTypeReading cval env phi ops.
Hypothesis checked:forall q,q<k->forall z,In z(data q)->FlatBlockAccessibility.DatumChecked ops env ctx z.
Hypothesis scoped:forall q,q<k->forall z,In z(data q)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis former_arity:forall q name,nth_error(ctxNames ctx)q=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids q).
Hypothesis graded:forall phi xs,HoleMonotonicity.SpineFit cval env phi base pds xs->forall q,q<k->forall z,In z(data q)->
  GradedOn cval env phi(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis sized:forall phi xs,HoleMonotonicity.SpineFit cval env phi base pds xs->forall q,q<k->forall z,In z(data q)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi(w phi)(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs z)).
Hypothesis former_apps:forall phi xs,HoleMonotonicity.SpineFit cval env phi base pds xs->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Definition value phi:=CurriedConstructorInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base pds m j.
Lemma member_bound:m<k.
Proof. apply InductiveBlocks.findNameIdx_sound in member;apply nth_error_Some;rewrite member;discriminate. Qed.
Lemma constructor_bound:j<length(FlatBlockAccessibility.fields ctx data m).
Proof. unfold FlatBlockAccessibility.fields;rewrite length_map;apply nth_error_Some;rewrite datum;discriminate. Qed.
Lemma constant_checked:checkConstantVal ops env cv=ret tt.
Proof. exact(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large cv nf cvTa cv' sorts constructor_run))). Qed.
Lemma fresh:Env_find env(cv_name cv)=None.
Proof. exact(proj1(checkConstantVal_inv ops env cv constant_checked)). Qed.
Lemma unreserved:Name_mem(cv_name cv)reservedBasisNames=false.
Proof. exact(proj1(proj2(checkConstantVal_inv ops env cv constant_checked))). Qed.
Lemma value_congr:forall phi phi',(forall n,phi n=phi' n)->value phi=value phi'.
Proof.
  intros phi phi' he;exact(CurriedValueTransfer.constructor_phi_congr C M H cval env ctx(ctxSort ctx)isorts ids data base pds
    (@em_cval_congr V ST env model)phi phi' he m j member_bound constructor_bound).
Qed.
Lemma value_mem:forall phi rho,value phi ∈ˢ interp cval env phi rho(cv_type cv).
Proof.
  intros phi rho;pose proof(CurriedConstructorInstallation.accepted_curried_constructor C M H cval env phi ctx(w phi)(u phi)ids data ops
    (whnf_reading phi)checked scoped former_arity OccChoice TupleExt TreeMeta p cvs find holes context_run
    env0 cv nf cvTa c m j(ctxSort ctx)prop large cv' sorts out d pds body base levels member datum constructor_run matches parameters
    (proj1(type_reading phi base))(graded phi)(sized phi)(former_apps phi))as hv.
  destruct(checkConstantVal_inv ops env cv constant_checked)as[h1[h2[h3[hbound rest]]]].
  rewrite(interp_closed cval env phi(cv_type cv)base rho hbound)in hv;exact hv.
Qed.
Definition installed:EnvModel(mkEnv(CICtor cv(ctxNumParams ctx)nf::env_consts env)(env_tables env)).
Proof.
  apply(extend_EnvModel_general env model(CICtor cv(ctxNumParams ctx)nf)value fresh).
  - exact value_congr.
  - intros phi rho;split;[exact(proj1(type_reading phi rho))|split;[exact(proj2(type_reading phi rho))|apply value_mem]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso;pose proof unreserved as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso;pose proof unreserved as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso;pose proof unreserved as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Theorem installed_value:forall phi,em_cval installed(cv_name cv)phi=value phi.
Proof. intro phi;change(extend_cval cval(cv_name cv)value(cv_name cv)phi=value phi);unfold extend_cval;rewrite Name_eqb_refl;reflexivity. Qed.
Theorem installed_preserves:forall name ci,Env_find env name=Some ci->forall phi,em_cval installed name phi=cval name phi.
Proof. intros name ci hc phi;change(extend_cval cval(cv_name cv)value name phi=cval name phi);exact(extend_cval_other cval (env:=env)(ci:=CICtor cv(ctxNumParams ctx)nf)(ci_c:=ci)value (c:=name)phi fresh hc). Qed.
Theorem installed_reading:forall e,constsResolve env e=true->forall phi rho,
  interp(em_cval installed)(mkEnv(CICtor cv(ctxNumParams ctx)nf::env_consts env)(env_tables env))phi rho e=interp cval env phi rho e.
Proof. intros e he phi rho;apply ResolvedReading.fresh_reading;[exact fresh|exact he]. Qed.
End Install.
End ConstructorEnvironmentInstallation.
Print Assumptions ConstructorEnvironmentInstallation.installed.
