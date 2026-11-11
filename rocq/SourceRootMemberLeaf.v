(** Root member holes read their actual recorded fibres even under later
    nested frames. The parameter variables evaluate to the fitted prefix,
    and installed level support removes the identity universe instance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping HoleMono SpineModel SourceSpines SourceFrame SourceOpenBindings HoleBindingSyntax MemberHoleAnnotations
  StoredLfpDatum StoredFormerSyntax StoredFormerLevels FittedSpine TupleTower SourceRootValuation SourceNodeReadback SourceNodeValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootMemberLeaf.
Import BlockPositivity OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:StoredLfpDatum.names datum=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members datum.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Theorem reading:forall phi base xs prog m,
  ctxNumParams ctx<=length xs->length(StoredLfpDatum.params datum phi)=ctxNumParams ctx->
  StoredLfpDatum.ParameterSat C M H datum phi(SourceRootValuation.parameters ctx base xs)->m<length(ctxNames ctx)->forall is,
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)phi
    (SourceRootValuation.parameters ctx base xs)(StoredLfpDatum.indexFields datum m phi)is->
  SpineModel.apps(SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog
    (hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is=
    P.app C M(StoredLfpDatum.carrier C M H datum phi(SourceRootValuation.parameters ctx base xs)m)
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m phi)is).
Proof.
  intros phi base xs prog m count stored_count sat bound is fit.
  assert(frames:Forall(SourceFrame.Frame(ctxNumParams ctx))(ctxParams ctx)).
  { rewrite <-param_count;apply Forall_forall;apply HoleBindingSyntax.frame_member;exact bindings. }
  rewrite(SourceNodeValuation.trueVal_image C M H cval env phi ctx base xs prog(ctxNumParams ctx+m)count ltac:(unfold hiAt;lia)).
  assert(root:SourceNodeValuation.imageValue C M H cval env phi ctx base xs prog(ctxNumParams ctx+m)=
    SourceNodeValuation.imageValue C M H cval env phi ctx base xs[](ctxNumParams ctx+m)).
  { unfold SourceNodeValuation.imageValue;rewrite <-(app_nil_r prog)at 1.
    rewrite SourceNodeReadback.image_suffix by(unfold hiAt;lia);reflexivity. }
  rewrite root,(SourceRootValuation.hole C M H cval env phi ctx base xs m count bound frames).
  assert(member:m<StoredLfpDatum.members datum)by(rewrite <-members;exact bound).
  destruct(StoredFormerSyntax.telescope env cval datum syntax m member)as[cv[caps[found rest]]].
  pose proof(common m cv caps member found)as declared.
  unfold SourceRootValuation.former;rewrite SourceSpines.reading,SpineModel.interp_apps,map_map.
  assert(values:map(fun a=>interp cval env phi(SourceRootValuation.parameters ctx base xs)(readAt(ctxNumParams ctx)a))(ctxParams ctx)=firstn(ctxNumParams ctx)xs).
  { pose proof(MemberHoleAnnotations.parameter_values cval env phi(ctxParams ctx)bindings(firstn(ctxNumParams ctx)xs)base
      ltac:(rewrite length_firstn,Nat.min_l by exact count;exact(eq_sym param_count)))as values.
    rewrite param_count in values;exact values. }
  unfold ST in *.
  rewrite values.
  assert(name:nth m(ctxNames ctx)NAnon=StoredLfpDatum.member datum m)by(unfold StoredLfpDatum.member;rewrite names;reflexivity).
  rewrite name;cbn[readAt closeN interp];rewrite found;cbn[toConstantVal];rewrite <-declared.
  rewrite(StoredFormerLevels.named env cval datum levels m cv caps member found phi),<-SpineModel.apps_append.
  apply(StoredLfpDatum.leaf C M H datum cval clause m member phi base(firstn(ctxNumParams ctx)xs)is);[|exact fit].
  apply FittedSpine.fixed;[rewrite length_firstn,Nat.min_l by exact count;exact(eq_sym stored_count)|exact sat].
Qed.
End Leaf.
End SourceRootMemberLeaf.
Print Assumptions SourceRootMemberLeaf.reading.
