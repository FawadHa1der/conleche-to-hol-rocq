(** The actual recorded constructor operator is constant when its original
    field domains omit member slots. Normalization uses only syntactic
    source frames/gaps; return-index equality follows from the executed
    occurrence guard. Thus no temporary semantic model or operator
    monotonicity premise is used to obtain the constant operator. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping SourceFrame FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FieldWalkFacts FieldInvariants CtorReturn IndexedCtor HoleGapPreservation FlatFieldGaps GapFieldReading
  NestedPosDeriv NestedPosShape NestedFieldGaps NestedRootData SourceNestedBlockAccessibility.
Import ListNotations.
Unset Implicit Arguments.
Module NestedNonrecursiveOperator.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame FlatPositivityMono HoleGapPreservation.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Definition normalFields ctx d:=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d).
Definition resultIndices ctx d:=map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)).
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env checkEnv:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(holes:list Expr)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list NestedRootData.Datum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids params).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u
  (HF.indices C M H cval env phi u ids params)frame(SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)).
Hypothesis whnf_frame:forall d e nf,Frame d e->opWhnf ops checkEnv d e=ret nf->Frame d nf.
Hypothesis whnf_gap:forall p d e nf,p<d->Gap p e->Frame d e->opWhnf ops checkEnv d e=ret nf->Gap p nf.
Hypothesis checked:forall m d,In d(data m)->NestedRootData.Checked ops checkEnv ctx holes d.
Hypothesis scoped:forall m d,In d(data m)->Frame(hiAt ctx 0)(NestedRootData.crest d).
Hypothesis original_gaps:forall m d,In d(data m)->forall p,ctxNumParams ctx<=p->p<hiAt ctx 0->
  FlatFieldGaps.PrefixGaps(NestedRootData.arity d)p(NestedRootData.crest d).
Lemma shape:forall m d,In d(data m)->NestedPosShape.FieldsFrame(hiAt ctx 0)(NestedRootData.fields d)/\
  Frame(hiAt ctx 0+NestedRootData.arity d)(NestedRootData.result d)/\length(NestedRootData.fields d)=NestedRootData.arity d.
Proof.
  intros m d inside;destruct(checked m d inside)as[unique[crest[ty[sv[trees[infer[sort[deriv rest]]]]]]]].
  pose proof(NestedPosShape.telescope ops checkEnv ctx(fun d e out run framed=>whnf_frame d e out framed run)_ _ deriv)as result.
  cbn[NestedPosShape.TelescopeOutput]in result;rewrite Nat.add_0_r in result.
  destruct(result(scoped m d inside))as[frames[res[kinds count]]];auto.
Qed.
Lemma field_frames:forall m d,In d(data m)->FlatFieldGaps.Frames(hiAt ctx 0)(NestedRootData.fields d)/\
  Frame(hiAt ctx 0+NestedRootData.arity d)(NestedRootData.result d).
Proof. intros m d inside;destruct(shape m d inside)as[frames[res count]];exact(conj frames res). Qed.
Lemma guard:forall m d,In d(data m)->
  forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)e))(getAppArgs(NestedRootData.result d))=true.
Proof. intros m d inside;destruct(checked m d inside)as[unique[crest[ty[sv[trees[infer[sort[deriv[unused[head result]]]]]]]]]];exact result. Qed.
Lemma field_gaps:forall m d,In d(data m)->Forall(GapFieldReading.Gaps(ctxNumParams ctx)(hiAt ctx 0))(NestedRootData.fields d).
Proof.
  intros m d inside;apply Forall_forall;intros e member p lower upper.
  destruct(checked m d inside)as[unique[crest[ty[sv[trees[infer[sort[deriv rest]]]]]]]].
  pose proof(NestedFieldGaps.derived ops checkEnv ctx whnf_frame whnf_gap _ _ deriv)as gaps.
  cbn[NestedFieldGaps.Result]in gaps;rewrite Nat.add_0_r in gaps.
  exact(proj1(Forall_forall _ _)(gaps p upper(original_gaps m d inside p lower upper)(scoped m d inside))e member).
Qed.
Lemma frames_agree:forall x y,HM.AgreeOff(HM.closedHoles(hiAt ctx 0)(ctxNumParams ctx)(hiAt ctx 0))(frame x)(frame y).
Proof.
  intros x y i hn;assert(hi:k<=i).
  { destruct(Nat.le_gt_cases k i);[assumption|exfalso;apply hn;unfold HM.closedHoles,hiAt;rewrite Nat.add_0_r;lia]. }
  rewrite !HF.frame_param by exact hi;reflexivity.
Qed.
Lemma field_fit:forall m d,In d(data m)->forall x y xs,
  (HM.SpineFit cval env phi(frame x)(normalFields ctx d)xs<->HM.SpineFit cval env phi(frame y)(normalFields ctx d)xs).
Proof.
  intros m d hd x y xs;apply GapFieldReading.fits with(lo:=ctxNumParams ctx)(hi:=hiAt ctx 0);
    [exact(field_gaps m d hd)|exact(proj1(field_frames m d hd))|lia|apply frames_agree].
Qed.
Lemma index_value:forall m d,In d(data m)->forall x y xs iw,length xs=NestedRootData.arity d->
  IndexedConstructors.indexValue C M H cval env phi iw(HM.consList xs(frame x))(resultIndices ctx d)=
  IndexedConstructors.indexValue C M H cval env phi iw(HM.consList xs(frame y))(resultIndices ctx d).
Proof.
  intros m d hd x y xs iw hl;unfold IndexedConstructors.indexValue,resultIndices;f_equal;rewrite !map_map;apply map_ext_in;intros e he.
  pose proof(proj2(field_frames m d hd))as[hw[hb hleaves]].
  apply(ConstructorReturnReading.return_guard_agree C M H cval env phi ctx(NestedRootData.arity d)(NestedRootData.result d)
    ltac:(split;[apply wscoped_range;exact hw|exact hb])(guard m d hd)u ids params x y xs hl e he).
Qed.
Lemma field_length:forall m d,In d(data m)->length(normalFields ctx d)=NestedRootData.arity d.
Proof.
  intros m d hd;unfold normalFields;rewrite ConstructorFieldInvariants.readFields_length.
  exact(proj2(proj2(shape m d hd))).
Qed.
Lemma index_row:forall m j d,nth_error(data m)j=Some d->nth j(SourceNestedBlockAccessibility.results ctx data m)[]=resultIndices ctx d.
Proof.
  intros m j d hd;unfold SourceNestedBlockAccessibility.results;rewrite nth_indep with(d':=resultIndices ctx NestedRootData.default)by(rewrite length_map;apply nth_error_Some;rewrite hd;discriminate).
  rewrite map_nth,(nth_error_nth _ _ NestedRootData.default hd);reflexivity.
Qed.
Theorem fibre:forall x y m idx,
  IndexedConstructors.blockFibre C M H cval env phi w(u m)(frame x)(SourceNestedBlockAccessibility.fields ctx data m)(SourceNestedBlockAccessibility.results ctx data m)idx=
  IndexedConstructors.blockFibre C M H cval env phi w(u m)(frame y)(SourceNestedBlockAccessibility.fields ctx data m)(SourceNestedBlockAccessibility.results ctx data m)idx.
Proof.
  intros x y m idx;apply(P.ext H);intro z;rewrite !(IndexedConstructors.blockFibre_members C M H).
  assert(step:forall x y j fs xs,nth_error(SourceNestedBlockAccessibility.fields ctx data m)j=Some fs->HM.SpineFit cval env phi(frame x)fs xs->
    IndexedConstructors.indexValue C M H cval env phi(u m)(HM.consList xs(frame x))(nth j(SourceNestedBlockAccessibility.results ctx data m)[])=idx->
    HM.SpineFit cval env phi(frame y)fs xs /\
    IndexedConstructors.indexValue C M H cval env phi(u m)(HM.consList xs(frame y))(nth j(SourceNestedBlockAccessibility.results ctx data m)[])=idx).
  { intros a b j fs xs hj hfit hidx;unfold SourceNestedBlockAccessibility.fields in hj;apply FlatBlockAccessibility.nth_error_mapped in hj as[d[hd ->]].
    assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
    assert(hl:length xs=NestedRootData.arity d)by(rewrite <-(field_length m d hin);exact(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)).
    split;[apply(proj1(field_fit m d hin a b xs));exact hfit|].
    rewrite(index_row m j d hd)in *;rewrite <-(index_value m d hin a b xs(u m)hl);exact hidx. }
  split;intros[j[fs[xs[hj[hfit[hidx hz]]]]]];exists j,fs,xs;split;[exact hj| |exact hj|].
  - destruct(step x y j fs xs hj hfit hidx)as[hf hi];auto.
  - destruct(step y x j fs xs hj hfit hidx)as[hf hi];auto.
Qed.
Theorem constant:forall x y m,op x m=op y m.
Proof. intros;unfold IndexedConstructors.operator;apply(Families.famOf_congr C M H);intros idx hi;apply fibre. Qed.
End Model.
End NestedNonrecursiveOperator.
Print Assumptions NestedNonrecursiveOperator.constant.
