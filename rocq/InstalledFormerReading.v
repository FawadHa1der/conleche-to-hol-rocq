(** Former assignments survive constructor installation and read as the
    checked former model's own LFP family. The earlier frozen assignment
    is transferred once using finite support; later reads use model growth. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity HoleMono FlatBlockAccess CurriedFormerInstall GeneratedMajorReading
  AssignedFormerApplications ResolvedBlockValues ResolvedReading DeclaredValueLevels EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module InstalledFormerReading.
Import BlockInstallation BlockPositivity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval0 cval1 cval2:Name->(Name->nat)->V)(env0 env1 env2:Env)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:nat->list Expr).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval0 c psi=cval0 c psi'.
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m c,nth_error(ctxNames ctx)m=Some c->exists ci,
  Env_find env1 c=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m c,nth_error(ctxNames ctx)m=Some c->forall phi,
  cval1 c phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids data base(pds m)m.
Theorem constant_read:forall phi m c,nth_error(ctxNames ctx)m=Some c->forall rho,
  interp cval2 env2 phi rho(EConst c(map LParam(ctxLps ctx)))=
  GeneratedMajorReading.former C M H cval1 env1 phi base(pds m)(ids m)(u phi m)
    (fun ps=>CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
      (HoleMonotonicity.consList ps base)m).
Proof.
  intros phi m c hc rho;destruct(metadata m c hc)as[ci[hci hl]].
  rewrite(GrowingReading.resolved _ _ _ _ growth12(EConst c(map LParam(ctxLps ctx)))ltac:(cbn[constsResolve];unfold BlockInstallation.resolved;rewrite hci;reflexivity)).
  exact(AssignedFormerApplications.constant_read C M H cval0 cval1 env0 env1 ctx isorts ids data base pds
    congr growth01 resolved declared sort_declared indices_declared metadata assignments phi m c hc rho).
Qed.
End Reading.
End InstalledFormerReading.
Print Assumptions InstalledFormerReading.constant_read.
