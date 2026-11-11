(** Root member coordinates equal their full stored carrier holes, including off-index applications. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping HoleMono SpineModel SourceSpines SourceFrame SourceOpenBindings HoleBindingSyntax MemberHoleAnnotations
  StoredLfpDatum StoredFormerSyntax StoredFormerLevels FittedSpine TupleTower SourceRootValuation SourceNodeReadback SourceNodeValuation StoredFormerSignature StoredFormerHole.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootMemberHole.
Import BlockPositivity OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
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
  StoredLfpDatum.ParameterSat C M H datum phi(SourceRootValuation.parameters ctx base xs)->m<length(ctxNames ctx)->
  SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog
    (hiAt ctx(length prog)-1-(ctxNumParams ctx+m))=
    StoredLfpDatum.holeValue C M H datum phi(SourceRootValuation.parameters ctx base xs)
      (StoredLfpDatum.carrier C M H datum phi(SourceRootValuation.parameters ctx base xs))m.
Proof.
  intros phi base xs prog m count stored_count sat bound.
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
  rewrite(StoredFormerLevels.named env cval datum levels m cv caps member found phi).
  apply(StoredFormerHole.applied C M H datum cval clause signature m phi base(firstn(ctxNumParams ctx)xs)member);[|exact sat].
  rewrite length_firstn,Nat.min_l by exact count;exact(eq_sym stored_count).
Qed.
End Leaf.
End SourceRootMemberHole.
Print Assumptions SourceRootMemberHole.reading.
