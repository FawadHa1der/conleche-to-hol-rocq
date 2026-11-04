(** Accessibility of actual flat positivity walks using annotated source
    reading contexts at precisely the related valuations. The checker
    service is SourceClaims.Red; the stronger global WhnfTypeReading
    assumption is not used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc HoleMono HoleAcc SourceFrame SourceClaims
  SourceFramedReading FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatAccessibility.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Module HM:=HoleMonotonicity.
Module HA:=HoleAccessibility.
Module FA:=FlatPositivityAcc.
Module SR:=SourceFramedReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation On:=(SR.On env model phi).
Local Abbreviation At:=(SR.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Proof. intros d e nf hf hr;exact(proj1(normal d e nf hr hf)). Qed.
Lemma flat_frame:forall ctx prog d kb e kind nf,FlatD ops env ctx prog d kb e kind nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Proof. intros;exact(FlatFieldGaps.flat_frame ops env ctx prog normal_frame d kb e kind nf H0 H1). Qed.
Lemma whnf_acc:forall d e nf w q r bound,On r d e->opWhnf ops env d e=ret nf->
  HA.AccOn C M H cv env phi w q r bound(readAt d nf)->HA.AccOn C M H cv env phi w q r bound(readAt d e).
Proof.
  intros d e nf w q r bound[he ht]hr ha.
  eapply(HA.accOn_eqOn C M H cv env phi)with(p:=fun rho=>At rho d e);[exact ht| |exact ha].
  intros rho h;exact(SR.equal env model phi rho d e nf h(normal d e nf hr)).
Qed.
Lemma whnf_pt:forall d e nf r,On r d e->opWhnf ops env d e=ret nf->
  HA.PtOn C M H cv env phi r(readAt d nf)->HA.PtOn C M H cv env phi r(readAt d e).
Proof.
  intros d e nf r[he ht]hr hp rho rho' hrel hx;destruct(ht rho rho' hrel)as[ha hb].
  change(P.mem C(P.pt C M)(interp cv env phi rho(readAt d e)))in hx.
  change(P.mem C(P.pt C M)(interp cv env phi rho'(readAt d e))).
  rewrite(SR.equal env model phi rho d e nf ha(normal d e nf hr))in hx.
  rewrite(SR.equal env model phi rho' d e nf hb(normal d e nf hr));exact(hp rho rho' hrel hx).
Qed.
Context(OccChoice:P.Meta(V->@HA.Occ V)).
Theorem flat:forall ctx prog d kb e kind nf,FlatD ops env ctx prog d kb e kind nf->
  hiAt ctx(length prog)<=d->forall w q r,FA.AccHoleFrame ctx prog d q r->On r d e->
  (w<>0->HA.PtFreeOn C M H q r)->
  HA.AccOn C M H cv env phi w q r(FA.fieldBound C M H cv env phi w(readAt d nf))(readAt d e) /\
  (w<>0->HA.PtOn C M H cv env phi r(readAt d e)).
Proof.
  intros ctx prog d kb e kind nf hd;induction hd;intros hdepth lev q r hframe hreading hfree.
  - pose proof(SR.normal env model phi r dep e w hreading(normal dep e w H0))as hwreading.
    assert(hconst:HM.ConstOn cv env phi r(readAt dep w)).
    { eapply FA.accNoOccurrence_const;[exact hframe|apply SR.scope;exact(proj1 hwreading)|exact H1]. }
    split.
    + eapply whnf_acc;[exact hreading|exact H0|apply FA.acc_const_bound;exact hconst].
    + intros hw;eapply whnf_pt;[exact hreading|exact H0|apply HA.constOn_ptOn;exact hconst].
  - pose proof(SR.normal env model phi r dep e(EForall a b)hreading(normal dep e(EForall a b)H0))as hab.
    pose proof(SR.scope _ _(proj1 hab))as hscoped.
    pose proof(SR.graded env model phi r dep(EForall a b)hab)as hgraded.
    assert(hconst:HM.ConstOn cv env phi r(readAt dep a)).
    { eapply FA.accNoOccurrence_const;[exact hframe|destruct hscoped as[hf hb];unfold Scoped;simpl in *;lia|exact H2]. }
    pose proof(SR.open_pi env model phi r dep a b hab)as hopen.
    change(On(HA.underBoth C M H cv env phi r(readAt dep a))(S dep)(instantiate1 b(EFVar dep a)0))in hopen.
    pose proof(SR.scope _ _(flat_frame ctx prog _ _ _ _ _ hd(proj1 hopen)))as hnfs.
    specialize(IHhd ltac:(lia)lev(HA.shiftQ q)(HA.underBoth C M H cv env phi r(readAt dep a))
      (FA.accHoleFrame_under C M H cv env phi ctx prog dep q r(readAt dep a)hdepth hframe)hopen
      (fun hw=>HA.ptFree_underBoth C M H cv env phi q r(readAt dep a)(hfree hw))).
    destruct IHhd as[hacc hpt];destruct hscoped as[hf hb];simpl in hf,hb.
    unfold readAt in hacc,hpt;revert hpt hacc;rewrite(closeN_open_binder b dep a 0 ltac:(lia)ltac:(lia));intros hpt hacc.
    assert(ht:HM.FibTyOn cv env phi r(readAt dep a)(closeN dep 1 b)).
    { intros rho rho' hr;destruct(hgraded rho rho' hr)as[[hw _][hw' _]];unfold readAt in hw,hw';simpl in hw,hw'.
      split;[exact(proj2(proj2(proj2 hw)))|exact(proj2(proj2(proj2 hw')))]. }
    split.
    + eapply whnf_acc;[exact hreading|exact H0|];unfold readAt;simpl;rewrite(closeN_abstract1 nf dep 0(proj1 hnfs)).
      apply(HA.accOn_pi C M H cv env phi OccChoice);assumption.
    + intros hw;eapply whnf_pt;[exact hreading|exact H0|];apply(HA.ptOn_pi C M H cv env phi);[exact hconst|exact ht|apply hpt;exact hw].
  - pose proof(SR.normal env model phi r dep e w hreading(normal dep e w H0))as hwreading.
    pose proof(SR.scope _ _(proj1 hwreading))as hscoped.
    assert(hargs:Forall(HM.ConstOn cv env phi r)(map(readAt dep)(getAppArgs w))).
    { apply Forall_forall;intros ea hea;apply in_map_iff in hea as[a[<- ha]].
      eapply FA.accNoOccurrence_const;[exact hframe| |].
      - pose proof(appArgs_scoped w dep hscoped)as hs;rewrite Forall_forall in hs;exact(hs a ha).
      - rewrite forallb_forall in H4;specialize(H4 a ha);apply negb_true_iff in H4;exact H4. }
    assert(hq:q(dep-1-i)(length(map(readAt dep)(getAppArgs w)))).
    { rewrite length_map;replace(length(getAppArgs w))with(nestArity ctx(keyName(holeKey h))-length(keyArgs(holeKey h)))by lia.
      exact(proj2 hframe i h H3). }
    split.
    + eapply whnf_acc;[exact hreading|exact H0|];rewrite(readAt_appFn w dep),H2;simpl.
      eapply FA.acc_bound_congr with(bound:=fun _=>P.unit C M).
      * intros rho;symmetry;apply FA.fieldBound_apps;discriminate.
      * apply(HA.accOn_holeApp C M H cv env phi);assumption.
    + intros hw;eapply whnf_pt;[exact hreading|exact H0|];rewrite(readAt_appFn w dep),H2;simpl.
      apply(HA.ptOn_holeApp C M H cv env phi q);[apply hfree;exact hw|exact hq].
Qed.
End Reading.
End SourceFlatAccessibility.
Print Assumptions SourceFlatAccessibility.flat.
