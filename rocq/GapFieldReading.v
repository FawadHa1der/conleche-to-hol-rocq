(** Missing source member variables imply equality of the actual closed
    field readings under any two candidate frames. This result does not
    require a candidate to satisfy the field telescope or the operator to
    be monotone, avoiding a circular temporary-model argument. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping MajorPreparation SourceFrame HoleMono FlatTeleAcc HoleGapPreservation FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module GapFieldReading.
Import BlockPositivity OpenTyping SourceFrame HoleGapPreservation.
Module HM:=HoleMonotonicity.
Definition Gaps lo hi e:=forall p,lo<=p->p<hi->Gap p e.
Lemma left:forall lo hi a b,Gaps lo hi(EApp a b)->Gaps lo hi a.
Proof. intros lo hi a b h p hp hp';exact(gap_left p a b(h p hp hp')). Qed.
Lemma right:forall lo hi a b,Gaps lo hi(EApp a b)->Gaps lo hi b.
Proof. intros lo hi a b h p hp hp';exact(gap_right p a b(h p hp hp')). Qed.
Theorem noocc:forall e lo hi,Gaps lo hi e->nestOcc[]lo hi e=false.
Proof.
  induction e;intros lo hi hg;cbn[nestOcc];try reflexivity.
  - destruct(lo<=?n)eqn:hl;[|reflexivity];destruct(n <? hi)eqn:hh;[|reflexivity].
    apply Nat.leb_le in hl;apply Nat.ltb_lt in hh;exfalso;exact(hg n hl hh n e(or_introl eq_refl)eq_refl).
  - rewrite(IHe1 _ _(left _ _ _ _ hg)),(IHe2 _ _(right _ _ _ _ hg));reflexivity.
  - rewrite(IHe1 _ _(left _ _ _ _ hg)),(IHe2 _ _(right _ _ _ _ hg));reflexivity.
  - rewrite(IHe1 _ _(left _ _ _ _ hg)),(IHe2 _ _(right _ _ _ _ hg));reflexivity.
  - change(Gaps lo hi(EApp e1(EApp e2 e3)))in hg.
    rewrite(IHe1 _ _(left _ _ _ _ hg)),(IHe2 _ _(left _ _ _ _(right _ _ _ _ hg))),(IHe3 _ _(right _ _ _ _(right _ _ _ _ hg)));reflexivity.
  - exact(IHe lo hi hg).
Qed.
Theorem closed:forall e lo hi d,Gaps lo hi e->Frame d e->HM.NoBVar(HM.closedHoles d lo hi)(readAt d e).
Proof.
  intros e lo hi d hg[hw[hb hl]];apply HM.readAt_noBVar with(names:=[]);[apply wscoped_range;exact hw|exact hb|apply noocc;exact hg].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem reading:forall e lo hi d rho rho',Gaps lo hi e->Frame d e->
  HM.AgreeOff(HM.closedHoles d lo hi)rho rho'->
  interp cval env phi rho(readAt d e)=interp cval env phi rho'(readAt d e).
Proof. intros;eapply HM.interp_noBVar;[eapply closed;eassumption|eassumption]. Qed.
Lemma agree_next:forall lo hi d (rho rho':nat->V) x,hi<=d->HM.AgreeOff(HM.closedHoles d lo hi)rho rho'->
  HM.AgreeOff(HM.closedHoles(S d)lo hi)(push x rho)(push x rho').
Proof.
  intros lo hi d rho rho' x hd hr[|i]hn;[reflexivity|cbn[push];apply hr;intro hh;apply hn;unfold HM.closedHoles in *;lia].
Qed.
Theorem fits:forall fs lo hi d,Forall(Gaps lo hi)fs->FlatFieldGaps.Frames d fs->hi<=d->forall rho rho' xs,
  HM.AgreeOff(HM.closedHoles d lo hi)rho rho'->
  (HM.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields d fs)xs<->
   HM.SpineFit cval env phi rho'(FlatTelescopeAccessibility.readFields d fs)xs).
Proof.
  induction fs as[|a fs ih];intros lo hi d hg hf hd rho rho'[|x xs]hr;cbn[FlatTelescopeAccessibility.readFields HM.SpineFit];try tauto.
  inversion hg;subst;destruct hf as[ha hfs].
  rewrite(reading a lo hi d rho rho' H1 ha hr),(ih lo hi(S d)H2 hfs ltac:(lia)(push x rho)(push x rho')xs(agree_next lo hi d rho rho' x hd hr));tauto.
Qed.
End Reading.
End GapFieldReading.
Print Assumptions GapFieldReading.fits.
