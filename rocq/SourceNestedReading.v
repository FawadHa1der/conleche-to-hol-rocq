(** Full keyed positivity normalization preserves the type reading at each
    satisfied annotated source context. No universal scoped-whnf semantic
    oracle is used. The output type grading and equality suffice for the
    retained semantic telescope, while source annotation contexts govern
    every recursive normalization call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatPosMono NestedPosDeriv NestedPosShape SourceFrame SourceClaims SourceFramedReading ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono NestedPositivity.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SourceFramedReading.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma at_normal:forall rho d e nf,At rho d e->opWhnf ops env d e=ret nf->At rho d nf.
Proof.
  intros rho d e nf[g[ht hs]]hr;exists g;split;[exact(proj1(SourceFramedReading.framed_normal env model phi g d e nf ht(normal d e nf hr)))|exact hs].
Qed.
Lemma at_frame:forall rho d e,At rho d e->SourceFrame.Frame d e.
Proof. intros rho d e[g[ht hs]];exact(proj1 ht). Qed.
Lemma normal_frame:forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Proof. intros d e nf hr hf;exact(proj1(normal d e nf hr hf)). Qed.
Variable ctx:NestCtx.
Definition OutputReading j:=match j with
  |field prog d kb e kind nf=>forall rho,At rho d e->
    TypeAt cv env phi rho d nf /\interp cv env phi rho(readAt d e)=interp cv env phi rho(readAt d nf)
  |_=>True end.
Theorem reading:forall j ts,PosD ops env ctx j ts->OutputReading j.
Proof.
  intros j ts deriv;induction deriv;cbn[OutputReading];try exact I.
  - intros rho ht;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e).
    + split;[apply SourceFramedReading.at_type;eapply at_normal;eassumption|exact(SourceFramedReading.equal env model phi rho dep e w ht(normal dep e w H))].
    + split;[apply SourceFramedReading.at_type;exact ht|reflexivity].
  - intros rho ht;pose proof(at_normal rho dep e(EForall a b)ht H)as hpi.
    pose proof(SourceFramedReading.scope _ _(at_frame rho dep _ hpi))as hscope.
    pose proof(SourceFramedReading.at_type env model phi rho dep _ hpi)as htpi.
    pose proof(SourceFramedReading.equal env model phi rho dep e(EForall a b)ht(normal dep e(EForall a b)H))as hepi.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _(at_frame rho dep _ hpi))as[hA[hwB[hbB hlB]]].
    pose proof(SourceFrame.frame_open dep a b hA hwB hbB hlB)as hopen.
    pose proof(SourceFramedReading.scope _ _(NestedPosShape.framed ops env ctx normal_frame _ _ deriv hopen))as hnf.
    assert(hb:readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
    { apply closeN_open_binder;destruct hscope;simpl in *;lia. }
    assert(hn:closeN dep 1(abstract1 nb dep 0)=readAt(S dep)nb)by(apply closeN_abstract1;exact(proj1 hnf)).
    destruct htpi as[hwpi htypi];unfold readAt in hwpi;cbn[closeN WellDenoted]in hwpi;destruct hwpi as[hwa[hta[hwb htb]]].
    assert(htbody:forall x,x ∈ˢ interp cv env phi rho(readAt dep a)->TypeAt cv env phi(push x rho)(S dep)nb /\
      interp cv env phi(push x rho)(closeN dep 1 b)=interp cv env phi(push x rho)(readAt(S dep)nb)).
    { intros x hx;pose proof(IHderiv(push x rho)(SourceFramedReading.at_open env model phi rho dep a b x hpi hx))as hi;rewrite hb in hi;exact hi. }
    split.
    + split.
      * unfold readAt;cbn[closeN WellDenoted];rewrite hn;split;[exact hwa|split;[exact hta|split]].
        -- intros x hx;exact(proj1(proj1(htbody x hx))).
        -- intros x hx;exact(proj2(proj1(htbody x hx))).
      * apply(@IsTy_piV V ST).
    + rewrite hepi;unfold readAt;cbn[closeN interp];rewrite hn;apply(@piV_congr V ST);intros x hx;exact(proj2(htbody x hx)).
  - intros rho ht;split;[apply SourceFramedReading.at_type;eapply at_normal;eassumption|exact(SourceFramedReading.equal env model phi rho dep e w ht(normal dep e w H))].
  - intros rho ht;split;[apply SourceFramedReading.at_type;eapply at_normal;eassumption|exact(SourceFramedReading.equal env model phi rho dep e w ht(normal dep e w H))].
  - intros rho ht;split;[apply SourceFramedReading.at_type;eapply at_normal;eassumption|exact(SourceFramedReading.equal env model phi rho dep e w ht(normal dep e w H))].
  - intros rho ht;split;[apply SourceFramedReading.at_type;eapply at_normal;eassumption|exact(SourceFramedReading.equal env model phi rho dep e w ht(normal dep e w H))].
Qed.
Theorem related:forall prog d kb e kind nf ts,PosD ops env ctx(field prog d kb e kind nf)ts->forall r,
  SourceFramedReading.On env model phi r d e->forall rho rho',r rho rho'->
  interp cv env phi rho(readAt d e)=interp cv env phi rho(readAt d nf) /\
  interp cv env phi rho'(readAt d e)=interp cv env phi rho'(readAt d nf).
Proof.
  intros prog d kb e kind nf ts hd r[hf hs]rho rho' hr;destruct(hs rho rho' hr)as[ha hb];split;
    [exact(proj2(reading _ _ hd rho ha))|exact(proj2(reading _ _ hd rho' hb))].
Qed.
End Reading.
End SourceNestedReading.
Print Assumptions SourceNestedReading.reading.
