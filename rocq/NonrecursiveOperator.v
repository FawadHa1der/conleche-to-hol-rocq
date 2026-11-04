(** The actual recorded constructor operator is constant when its original
    field domains omit member slots. Normalization uses only syntactic
    source frames/gaps; return-index equality follows from the executed
    occurrence guard. Thus no temporary semantic model or operator
    monotonicity premise is used to obtain the constant operator. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping SourceFrame FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FieldWalkFacts FieldInvariants CtorReturn IndexedCtor HoleGapPreservation FlatFieldGaps GapFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module NonrecursiveOperator.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame FlatPositivityMono HoleGapPreservation.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module FB:=FlatBlockAccessibility.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env checkEnv:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FB.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids params).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u
  (HF.indices C M H cval env phi u ids params)frame(FB.fields ctx data)(FB.results ctx data)).
Hypothesis whnf_frame:forall d e nf,Frame d e->opWhnf ops checkEnv d e=ret nf->Frame d nf.
Hypothesis whnf_gap:forall p d e nf,p<d->Gap p e->Frame d e->opWhnf ops checkEnv d e=ret nf->Gap p nf.
Hypothesis checked:forall m d,In d(data m)->FB.DatumChecked ops checkEnv ctx d.
Hypothesis scoped:forall m d,In d(data m)->Frame(hiAt ctx 0)(FB.datumCrest d).
Hypothesis original_gaps:forall m d,In d(data m)->forall p,ctxNumParams ctx<=p->p<hiAt ctx 0->
  FlatFieldGaps.PrefixGaps(FB.datumN d)p(FB.datumCrest d).
Lemma field_frames:forall m d,In d(data m)->FlatFieldGaps.Frames(hiAt ctx 0)(FB.datumNormals d) /\
  Frame(hiAt ctx 0+FB.datumN d)(FB.datumResult d).
Proof.
  intros m d hd;eapply FlatFieldGaps.fields_frames;[exact whnf_frame|exact(proj1(checked m d hd))|exact(scoped m d hd)].
Qed.
Lemma field_gaps:forall m d,In d(data m)->Forall(GapFieldReading.Gaps(ctxNumParams ctx)(hiAt ctx 0))(FB.datumNormals d).
Proof.
  intros m d hd;apply Forall_forall;intros e he p hp hp'.
  pose proof(proj2(FlatFieldGaps.fields ops checkEnv ctx[]whnf_frame whnf_gap _ _ _ _ _ _ _ (proj1(checked m d hd))p hp'
    (original_gaps m d hd p hp hp')(scoped m d hd)))as hg.
  rewrite Forall_forall in hg;exact(hg e he).
Qed.
Lemma frames_agree:forall x y,HM.AgreeOff(HM.closedHoles(hiAt ctx 0)(ctxNumParams ctx)(hiAt ctx 0))(frame x)(frame y).
Proof.
  intros x y i hn;assert(hi:k<=i).
  { destruct(Nat.le_gt_cases k i);[assumption|exfalso;apply hn;unfold HM.closedHoles,hiAt;rewrite Nat.add_0_r;lia]. }
  rewrite !HF.frame_param by exact hi;reflexivity.
Qed.
Lemma field_fit:forall m d,In d(data m)->forall x y xs,
  (HM.SpineFit cval env phi(frame x)(FB.normalFields ctx d)xs<->HM.SpineFit cval env phi(frame y)(FB.normalFields ctx d)xs).
Proof.
  intros m d hd x y xs;apply GapFieldReading.fits with(lo:=ctxNumParams ctx)(hi:=hiAt ctx 0);
    [exact(field_gaps m d hd)|exact(proj1(field_frames m d hd))|lia|apply frames_agree].
Qed.
Lemma index_value:forall m d,In d(data m)->forall x y xs iw,length xs=FB.datumN d->
  IndexedConstructors.indexValue C M H cval env phi iw(HM.consList xs(frame x))(FB.resultIndices ctx d)=
  IndexedConstructors.indexValue C M H cval env phi iw(HM.consList xs(frame y))(FB.resultIndices ctx d).
Proof.
  intros m d hd x y xs iw hl;unfold IndexedConstructors.indexValue,FB.resultIndices;f_equal;rewrite !map_map;apply map_ext_in;intros e he.
  pose proof(proj2(field_frames m d hd))as[hw[hb hleaves]].
  apply(ConstructorReturnReading.return_guard_agree C M H cval env phi ctx(FB.datumN d)(FB.datumResult d)
    ltac:(split;[apply wscoped_range;exact hw|exact hb])(proj2(proj2(checked m d hd)))u ids params x y xs hl e he).
Qed.
Lemma field_length:forall m d,In d(data m)->length(FB.normalFields ctx d)=FB.datumN d.
Proof.
  intros m d hd;unfold FB.normalFields;rewrite ConstructorFieldInvariants.readFields_length.
  exact(proj2(proj2(ConstructorFieldWalk.fieldsD_lengths ops checkEnv ctx[]_ _ _ _ _ _ _(proj1(checked m d hd))))).
Qed.
Lemma index_row:forall m j d,nth_error(data m)j=Some d->nth j(FB.results ctx data m)[]=FB.resultIndices ctx d.
Proof.
  intros m j d hd;unfold FB.results;rewrite nth_indep with(d':=FB.resultIndices ctx FB.defaultDatum)by(rewrite length_map;apply nth_error_Some;rewrite hd;discriminate).
  rewrite map_nth,(nth_error_nth _ _ FB.defaultDatum hd);reflexivity.
Qed.
Theorem fibre:forall x y m idx,
  IndexedConstructors.blockFibre C M H cval env phi w(u m)(frame x)(FB.fields ctx data m)(FB.results ctx data m)idx=
  IndexedConstructors.blockFibre C M H cval env phi w(u m)(frame y)(FB.fields ctx data m)(FB.results ctx data m)idx.
Proof.
  intros x y m idx;apply(P.ext H);intro z;rewrite !(IndexedConstructors.blockFibre_members C M H).
  assert(step:forall x y j fs xs,nth_error(FB.fields ctx data m)j=Some fs->HM.SpineFit cval env phi(frame x)fs xs->
    IndexedConstructors.indexValue C M H cval env phi(u m)(HM.consList xs(frame x))(nth j(FB.results ctx data m)[])=idx->
    HM.SpineFit cval env phi(frame y)fs xs /\
    IndexedConstructors.indexValue C M H cval env phi(u m)(HM.consList xs(frame y))(nth j(FB.results ctx data m)[])=idx).
  { intros a b j fs xs hj hfit hidx;unfold FB.fields in hj;apply FB.nth_error_mapped in hj as[d[hd ->]].
    assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
    assert(hl:length xs=FB.datumN d)by(rewrite <-(field_length m d hin);exact(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)).
    split;[apply(proj1(field_fit m d hin a b xs));exact hfit|].
    rewrite(index_row m j d hd)in *;rewrite <-(index_value m d hin a b xs(u m)hl);exact hidx. }
  split;intros[j[fs[xs[hj[hfit[hidx hz]]]]]];exists j,fs,xs;split;[exact hj| |exact hj|].
  - destruct(step x y j fs xs hj hfit hidx)as[hf hi];auto.
  - destruct(step y x j fs xs hj hfit hidx)as[hf hi];auto.
Qed.
Theorem constant:forall x y m,op x m=op y m.
Proof. intros;unfold IndexedConstructors.operator;apply(Families.famOf_congr C M H);intros idx hi;apply fibre. Qed.
End Model.
End NonrecursiveOperator.
Print Assumptions NonrecursiveOperator.constant.
