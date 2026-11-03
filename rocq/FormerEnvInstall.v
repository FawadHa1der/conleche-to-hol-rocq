(** Assign an actual LFP former to its declared member name. Its universe
    membership follows from the derived carrier at every parameter spine;
    candidate constructor typing is not assumed to build the former model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity HoleMono FlatBlockAccess CurriedFormerInstall CurriedValueTransfer ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module FormerEnvironmentInstallation.
Import BlockInstallation BlockPositivity.
Section Install.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(cv:ConstantVal)(caps:IndCaps)(m:nat)(pds:list Expr)(s:Level).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Hypothesis checked:checkConstantVal ops env cv=ret tt.
Hypothesis member:m<length(ctxNames ctx).
Hypothesis type_shape:cv_type cv=InductiveBlocks.mkPis pds(InductiveBlocks.mkPis(ids m)(ESort s)).
Hypothesis sort_agree:forall phi,Level_eval phi s=Level_eval phi(ctxSort ctx).
Hypothesis type_reading:forall phi rho,WellDenoted cval env phi rho(cv_type cv) /\ IsTy(interp cval env phi rho(cv_type cv)).
Definition value phi:=CurriedFormerInstallation.curried C M H cval env phi ctx(Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids data base pds m.
Lemma fresh:Env_find env(cv_name cv)=None.
Proof. exact(proj1(checkConstantVal_inv ops env cv checked)). Qed.
Lemma unreserved:Name_mem(cv_name cv)reservedBasisNames=false.
Proof. exact(proj1(proj2(checkConstantVal_inv ops env cv checked))). Qed.
Lemma value_congr:forall phi phi',(forall n,phi n=phi' n)->value phi=value phi'.
Proof.
  intros phi phi' he;exact(CurriedValueTransfer.former_phi_congr C M H cval env ctx(ctxSort ctx)isorts ids data base pds
    (@em_cval_congr V ST env model)phi phi' he m member).
Qed.
Lemma value_mem:forall phi rho,value phi ∈ˢ interp cval env phi rho(cv_type cv).
Proof.
  intros phi rho;pose proof(CurriedFormerInstallation.curried_mem C M H cval env phi ctx(Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids data base pds m s member(sort_agree phi))as hv.
  rewrite <-type_shape in hv.
  destruct(checkConstantVal_inv ops env cv checked)as[h1[h2[h3[hbound rest]]]].
  rewrite(interp_closed cval env phi(cv_type cv)base rho hbound)in hv;exact hv.
Qed.
Definition installed:EnvModel(mkEnv(CIInd cv caps::env_consts env)(env_tables env)).
Proof.
  apply(extend_EnvModel_general env model(CIInd cv caps)value fresh).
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
Proof. intros name ci hc phi;change(extend_cval cval(cv_name cv)value name phi=cval name phi);exact(extend_cval_other cval (env:=env)(ci:=CIInd cv caps)(ci_c:=ci)value (c:=name)phi fresh hc). Qed.
Theorem installed_reading:forall e,constsResolve env e=true->forall phi rho,
  interp(em_cval installed)(mkEnv(CIInd cv caps::env_consts env)(env_tables env))phi rho e=interp cval env phi rho e.
Proof. intros e he phi rho;apply ResolvedReading.fresh_reading;[exact fresh|exact he]. Qed.
End Install.
End FormerEnvironmentInstallation.
Print Assumptions FormerEnvironmentInstallation.installed.
