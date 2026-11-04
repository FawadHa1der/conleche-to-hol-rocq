(** Named recursor lookup reads its frozen graph and prefix assignment.
    Generated recursive-call arguments still read in the later recursor
    environment; their exact values are determined by source prefix slots.
    No semantic replay of positivity in that later environment is needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono FlatBlockAccess FlatTeleAcc HoleMono HoleFrame RecursiveMinor FrozenBlockRecursor
  ResolvedBlockValues DeclaredValueLevels FrozenRecursorInvariance EnvironmentGrowth GrowingReading GeneratedLambdaReading GeneratedPrefixReading.
Import ListNotations.
Unset Implicit Arguments.
Module AssignedFrozenRecursorReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Named.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval prefix_cval cval':Name->(Name->nat)->V)(env prefix_env env':Env)(ops:CheckerOps)(ctx:NestCtx)(ks:list Name)
  (sort elim:Level)(isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi sort).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation out phi:=(Level_eval phi elim).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis prefix_congr:forall c psi psi',(forall n,psi n=psi' n)->prefix_cval c psi=prefix_cval c psi'.
Hypothesis declared:DeclaredValueLevels.Support ks ctx ids data prefix.
Hypothesis sort_defined:Level_allParamsDefined ks sort=true.
Hypothesis elim_defined:Level_allParamsDefined ks elim=true.
Hypothesis indices_defined:forall q,q<k->Level_allParamsDefined ks(isorts q)=true.
Hypothesis whnf:forall phi,WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Variables(m:nat)(name:Name)(ci:ConstantInfo).
Hypothesis member:m<k.
Hypothesis metadata:Env_find env' name=Some ci.
Hypothesis levels:cv_lparams(toConstantVal ci)=ks.
Hypothesis assignment:forall phi,cval' name phi=
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi ctx(w phi)(u phi)ids data base prefix(out phi)motivePos minorPos slots m.
Theorem constant_read:forall phi rho,
  interp cval' env' phi rho(EConst name(map LParam ks))=
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi ctx(w phi)(u phi)ids data base prefix(out phi)motivePos minorPos slots m.
Proof.
  intros phi rho;cbn[interp];rewrite metadata,levels,assignment.
  rewrite(FrozenRecursorInvariance.value_identity C M H cval prefix_cval env prefix_env phi ops ctx ks sort elim isorts ids data base prefix motivePos minorPos slots
    congr prefix_congr sort_defined elim_defined indices_defined declared(whnf phi)checked scoped arity slots_checked m member).
  reflexivity.
Qed.
Theorem generated_prefix_read:forall g rp,
  length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  forall phi values fields rho,length values=rp->
  HoleMonotonicity.SpineFit prefix_cval prefix_env phi base prefix values->
  interp cval' env' phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(rp+length fields)(mkAppN(EConst name(map LParam ks))(GeneratedLambdaReading.prefixVars g rp)))=
  FrozenBlockRecursor.atPrefix C M H cval env phi ctx(w phi)(u phi)ids data base(out phi)motivePos minorPos slots values m.
Proof.
  intros g rp hlen hparams phi values fields rho hv hf;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_map.
  cbn[closeN];rewrite constant_read.
  pose proof(GeneratedPrefixReading.prefix_values C M H cval' env' phi g rp hlen hparams values fields rho hv)as hp.
  unfold ST,readAt in hp;unfold ST;rewrite hp.
  exact(FrozenBlockRecursor.prefix_app C M H cval prefix_cval env prefix_env phi ctx(w phi)(u phi)ids data base prefix(out phi)motivePos minorPos slots m values hf).
Qed.
End Named.
End AssignedFrozenRecursorReading.
Print Assumptions AssignedFrozenRecursorReading.constant_read.
Print Assumptions AssignedFrozenRecursorReading.generated_prefix_read.
