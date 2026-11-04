(** Construct the exact temporary former model from the accepted source
    run. The returned assignment uses the same raw index/parameter fields
    as the constructor stage, without a caller-supplied former model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockHoleFacts FormerCheckFacts FormerLookupFacts FlatBlockAccess CurriedFormerInstall FormerBlockInstall AcceptedFormerInstall
  AcceptedMotiveRange AcceptedIndexBounds EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructedFormerStage.
Import BlockInstallation BlockPositivity.
Lemma nodup_bool:forall ns,NoDup ns->Name_nodup ns=true.
Proof.
  induction ns as[|a ns ih];intro hn;[reflexivity|].
  apply NoDup_cons_iff in hn as[ha hn];cbn[Name_nodup];rewrite ih by exact hn.
  destruct(Name_mem a ns)eqn:he;[apply FormerCheckFacts.name_mem_true in he;contradiction|reflexivity].
Qed.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(indexRows:list(list Level))(data:nat->list FlatBlockAccessibility.CtorDatum).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall phi rho,
  WellDenoted(em_cval model0)env0 phi rho(cv_type cv) /\IsTy(interp(em_cval model0)env0 phi rho(cv_type cv)).
Definition indices m:=FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV).
Definition parameters m:=AcceptedMotiveRange.parameters cvs ctx m.
Definition sorts:=AcceptedIndexBounds.level ctx indexRows.
Lemma np:ctxNumParams ctx=InductiveBlocks.bs_nP rawp.
Proof.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));
    exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))).
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run). Qed.
Lemma raw_unique:Name_nodup(InductiveBlocks.memberNames rawp)=true.
Proof.
  rewrite <-(proj1(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)),names;apply nodup_bool;exact unique.
Qed.
Definition stage:=AcceptedFormerInstallation.installed C M H env0 model0 ops rawp isRec env1 cvs p ctx(Env_find env1)holes
  sorts data accepted raw_unique context_run types.
Definition model:EnvModel env1:=projT1 stage.
Theorem growth:EnvironmentGrowth.Grows env0(em_cval model0)env1(em_cval model).
Proof. exact(proj1(projT2 stage)). Qed.
Theorem assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  em_cval model name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx(Level_eval phi(ctxSort ctx))
    (fun q=>Level_eval phi(sorts q))indices data(fun _:nat=>P.empty C M)(parameters m)m.
Proof.
  intros m name hn phi;assert(hm:m<length cvs).
  { assert(hm:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hn;discriminate).
    rewrite <-names,length_map in hm;exact hm. }
  pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV hm)as hcv.
  assert(hname:cv_name(nth m cvs InductiveBlocks.defaultCV)=name).
  { rewrite <-names,nth_error_map,hcv in hn;inversion hn;reflexivity. }
  pose proof(proj2(proj2(projT2 stage)m _ hcv)phi)as hv;rewrite hname in hv.
  etransitivity;[exact hv|].
  unfold FormerBlockInstallation.value,AcceptedFormerInstallation.indices,AcceptedFormerInstallation.parameters,
    AcceptedFormerInstallation.memberCV,indices,parameters,AcceptedMotiveRange.parameters.
  rewrite np;reflexivity.
Qed.
End Stage.
End ConstructedFormerStage.
Print Assumptions ConstructedFormerStage.assignments.
