(** A fitted generated prefix supplies the actual initial context for
    the complete positivity walk. Every reached node then has its actual
    ancestor bindings, satisfaction, source run and fitted stored frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor CoreReduction CoreKnot OpenSyntaxFacts HoleMono FlatTeleAcc
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings GeneratedPrefixClosed BlockHoleFacts CrestBindingSyntax FlatConstructorInstall
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredContainerCoverage
  NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeRuns SourceNodeScopes SourceNodeBindingMotive SourceNodeBindings
  SourceNodeContextMotive SourceNodeContexts SourceNodeValuation SourceNodeList SourceNodeTrueParameters SourcePrefixRootContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrefixNodeContexts.
Import BlockInstallation BlockPositivity BlockRecursors NestedPositivity CoreReduction CoreKnot.
Section Prefix.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (ctx:NestCtx)(own:StoredLfpDatum.Data V)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation root:=(ctxParams ctx++holes).
Hypothesis clause:StoredLfpDatum.Clause C M H own cval.
Hypothesis signature:StoredFormerSignature.Holds C M H own cval.
Hypothesis own_syntax:StoredFormerSyntax.Holds env cval own.
Hypothesis names:StoredLfpDatum.names own=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members own.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis stored_count:length(StoredLfpDatum.params own phi)=ctxNumParams ctx.
Hypothesis hole_run:nestHoles ctx=Some holes.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceClaims.Red env model phi d e w.
Variables(g:ClassGen)(pre:list Expr)(m:nat)(cv:ConstantVal)(caps:IndCaps)(tail:Expr)(base:nat->V)(xs:list V).
Hypothesis prefix:prefixBinders g=Some pre.
Hypothesis params:ctxParams ctx=genParams g.
Hypothesis number:ctxNumParams ctx=genNumParams g.
Hypothesis member:m<StoredLfpDatum.members own.
Hypothesis found:Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps).
Hypothesis opened:openPisAtFvars(genNumParams g)(cv_type cv)0=Some(genParams g,tail).
Hypothesis fit:HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Lemma initial:ctxNumParams ctx<=length xs /\SourceOpenBindings.Bound root /\
  SourceNodeContextMotive.Ready cval env phi ctx root trueVal[].
Proof.
  exact(SourcePrefixRootContext.fitted C M H env model phi ctx own holes clause signature own_syntax names members common lookup
    stored_count hole_run g pre m cv caps tail base xs prefix params number member found opened fit).
Qed.
Lemma root_depth:length root=hiAt ctx 0.
Proof.
  rewrite length_app,(proj1(BlockHoleFacts.nestHoles_vars ctx holes hole_run)),params.
  rewrite(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)),<-number;unfold hiAt;lia.
Qed.
Lemma parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Proof.
  rewrite params;apply Forall_forall;intros e inside;apply In_nth_error in inside as[i entry].
  destruct(proj2(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)i e entry)as[ty ->];reflexivity.
Qed.
Definition Node t:=SourceNodeRuns.Runs ops env ctx t /\SourceNodeScopes.NodeScoped ctx t /\
  SourceNodeBindingMotive.Node ctx root t /\SourceNodeContextMotive.Node cval env phi ctx root trueVal t /\
  StoredLfpDatum.ParameterSat C M H(SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
    (UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
    (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Lemma collect:forall j trees,PosD ops env ctx j trees->SourceNodeScopes.ForestScoped ctx trees->
  SourceNodeBindingMotive.Forest ctx root trees->SourceNodeContextMotive.Forest cval env phi ctx root trueVal trees->
  Forall Node(SourcePosTree.forest trees).
Proof.
  intros j trees deriv scopes bindings contexts;apply Forall_forall;intros t inside.
  pose proof(proj1(Forall_forall _ _)(SourceNodeRuns.derived ops env ctx j trees deriv)t inside)as run.
  pose proof(proj1(Forall_forall _ _)bindings t inside)as bound.
  pose proof(proj1(Forall_forall _ _)contexts t inside)as satisfied.
  split;[exact run|split;[exact(proj1(Forall_forall _ _)scopes t inside)|split;[exact bound|split;[exact satisfied|]]]].
  exact(SourceNodeTrueParameters.checked C M H TupleExt env model phi mode ctx own presentations cover signatures syntax readings
    infer_calls defeq_calls eager_calls fuel t root base xs run root_depth(proj1 initial)bound satisfied).
Qed.
Theorem telescope:forall nf crest kinds fields res trees,
  SourceVariableBindings.Known root crest->SourceFrame.Frame(hiAt ctx 0)crest->
  PosD ops env ctx(tele[](hiAt ctx 0)nf 0 crest kinds fields res)trees->Forall Node(SourcePosTree.forest trees).
Proof.
  intros nf crest kinds fields res trees known framed deriv.
  destruct initial as[count[bound ready]].
  apply(collect _ trees deriv).
  - exact(SourceNodeScopes.derived ops env ctx _ trees deriv ltac:(constructor)).
  - pose proof(SourceNodeBindings.derived C M H env model phi ops ctx root presentations cover syntax readings root_depth normal _ trees deriv)as walk.
    cbn[SourceNodeBindingMotive.Result]in walk;rewrite Nat.add_0_r in walk.
    apply(walk root root_depth bound known framed);[apply Nat.le_refl|].
    cbn[length];rewrite <-root_depth,firstn_all,SourceStackBindings.empty;reflexivity.
  - pose proof(SourceNodeContexts.derived C M H env model phi mode fuel ctx base xs root count parameters ready
      infer_calls defeq_calls eager_calls presentations cover signatures levels syntax readings root_depth normal _ trees deriv)as walk.
    cbn[SourceNodeContextMotive.Result]in walk;rewrite Nat.add_0_r in walk.
    apply(walk ready root root_depth bound known framed);[apply Nat.le_refl|].
    cbn[length];rewrite <-root_depth,firstn_all,SourceStackBindings.empty;reflexivity.
Qed.
Theorem seed:forall key trees,Forall(SourceVariableBindings.Known root)(keyArgs key)->
  PosD ops env ctx(NestedPositivity.seed key)trees->Forall Node(SourcePosTree.forest trees).
Proof.
  intros key trees known deriv;destruct initial as[count[bound ready]].
  apply(collect _ trees deriv).
  - exact(SourceNodeScopes.derived ops env ctx _ trees deriv).
  - exact(SourceNodeBindings.derived C M H env model phi ops ctx root presentations cover syntax readings root_depth normal _ trees deriv bound known).
  - exact(SourceNodeContexts.derived C M H env model phi mode fuel ctx base xs root count parameters ready
      infer_calls defeq_calls eager_calls presentations cover signatures levels syntax readings root_depth normal _ trees deriv ready bound known).
Qed.
Theorem constructor:forall ctor nf crest kinds fields res trees,
  checkConstantVal ops env ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
    (instantiateLevels(cv_lparams ctor)(map LParam(ctxLps ctx))(cv_type ctor))=Some crest->
  PosD ops env ctx(tele[](hiAt ctx 0)nf 0 crest kinds fields res)trees->Forall Node(SourcePosTree.forest trees).
Proof.
  intros ctor nf crest kinds fields res trees checked same run deriv.
  rewrite same,BlockHoleFacts.instantiateLevels_identity in run.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ checked)as[closed bounded].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars ctx holes hole_run))as size.
  pose proof(proj1(proj2 initial))as bound.
  apply(telescope nf crest kinds fields res trees);[| |exact deriv].
  - exact(CrestBindingSyntax.known(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)crest root
      (eq_sym size)ltac:(lia)bounded(SourceOpenBindings.self root bound)run).
  - rewrite <-root_depth.
    exact(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)crest
      (eq_sym size)ltac:(lia)bounded bound run).
Qed.
End Prefix.
End SourcePrefixNodeContexts.
Print Assumptions SourcePrefixNodeContexts.telescope.
Print Assumptions SourcePrefixNodeContexts.seed.
Print Assumptions SourcePrefixNodeContexts.constructor.
