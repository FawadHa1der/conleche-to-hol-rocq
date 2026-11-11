(** Fitting the actual generated recursor prefix establishes the whole
    initial source root context. The retained first former and stored
    mutual parameter clause discharge all root satisfaction premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor HoleMono FlatTeleAcc SourceFrame OpenSyntaxFacts SourceConstants SourceLevelSupport SourceVariableBindings SourceOpenBindings
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax GeneratedParameterSatisfaction SourceRootValuation
  SourceRootStoredParameters SourceRootStoredContext SourceNodeValuation SourceNodeContextMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrefixRootContext.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Prefix.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis names:StoredLfpDatum.names datum=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members datum.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis stored_count:length(StoredLfpDatum.params datum phi)=ctxNumParams ctx.
Hypothesis hole_run:nestHoles ctx=Some holes.
Theorem fitted:forall g pre m cv caps tail base xs,
  prefixBinders g=Some pre->ctxParams ctx=genParams g->ctxNumParams ctx=genNumParams g->
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  openPisAtFvars(genNumParams g)(cv_type cv)0=Some(genParams g,tail)->
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  ctxNumParams ctx<=length xs /\SourceOpenBindings.Bound(ctxParams ctx++holes) /\
  SourceNodeContextMotive.Ready cval env phi ctx(ctxParams ctx++holes)
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs)[].
Proof.
  intros g pre m cv caps tail base xs prefix params number member found opened fit.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m member)
    as[other[info[entry[rawBound[closed[declared rest]]]]]].
  rewrite found in entry;inversion entry;subst other info.
  assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
  pose proof(SourceLevelSupport.raw_type env model _ _ found(conj declared(conj closed bounded))phi)as typed.
  destruct(GeneratedParameterSatisfaction.satisfied C M H cval env phi g pre(cv_type cv)tail prefix closed bounded typed opened xs base fit)
    as[count satisfied].
  rewrite <-number,<-params in satisfied;rewrite <-number in count;split;[exact count|].
  assert(param_count:length(ctxParams ctx)=ctxNumParams ctx).
  { rewrite params,number;exact(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)). }
  assert(bindings:SourceOpenBindings.Bound(ctxParams ctx)).
  { rewrite params;exact(proj1(SourceOpenBindings.closed _ _ _ _ closed bounded opened)). }
  apply(SourceRootStoredContext.satisfied C M H env model phi ctx datum base xs holes clause syntax names members common lookup
    param_count stored_count bindings hole_run count satisfied).
  apply(SourceRootStoredParameters.opened C M H env cval datum clause signature syntax m cv caps(ctxNumParams ctx)(ctxParams ctx)tail
    phi base(firstn(ctxNumParams ctx)xs)member found stored_count).
  - rewrite params,number;exact opened.
  - rewrite length_firstn,Nat.min_l;assumption||reflexivity.
  - exact satisfied.
Qed.
End Prefix.
End SourcePrefixRootContext.
Print Assumptions SourcePrefixRootContext.fitted.
