(** Accessibility extracted from accepted ordinary positivity derivations.
    Supports are bounded by an explicit set computed from the walk's normal
    form. No accessibility conclusion is an input to the theorem. Whnf type
    preservation, grading and hole-frame admissibility remain explicit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Sigma Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono HoleMono HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module FlatPositivityAcc.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Module HA := HoleAccessibility.
Module HM := HoleMonotonicity.
Module F := Families.
Lemma abstract1_bounds : forall e d k,
  fvarRange e <= S d -> bvarBound e <= k ->
  fvarRange (abstract1 e d k) <= d /\ bvarBound (abstract1 e d k) <= S k.
Proof.
  induction e; intros d k hf hb; simpl in *; try (split; lia).
  - destruct (n =? d) eqn:hn; simpl; [split; lia|]. apply Nat.eqb_neq in hn; split; lia.
  - destruct (IHe1 d k ltac:(lia) ltac:(lia)), (IHe2 d k ltac:(lia) ltac:(lia)); split; lia.
  - destruct (IHe1 d k ltac:(lia) ltac:(lia)), (IHe2 d (S k) ltac:(lia) ltac:(lia)); split; lia.
  - destruct (IHe1 d k ltac:(lia) ltac:(lia)), (IHe2 d (S k) ltac:(lia) ltac:(lia)); split; lia.
  - destruct (IHe1 d k ltac:(lia) ltac:(lia)), (IHe2 d k ltac:(lia) ltac:(lia)), (IHe3 d (S k) ltac:(lia) ltac:(lia)); split; lia.
  - apply IHe; assumption.
Qed.
Section Reading.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Context (OccChoice : P.Meta (V -> @HA.Occ V)).
Fixpoint fieldBound w e (rho : nat -> V) : V := match e with
  | EForall a b => HA.piBound C M H cval env phi w a (fieldBound w b) rho
  | _ => P.unit C M end.
Lemma fieldBound_small : forall e w rho, HA.SmallAt C M w (fieldBound w e rho).
Proof.
  induction e; intros w rho hw; simpl; try (apply (P.tg_sing_mem M H); [apply (P.tg_positive M H); exact hw|apply (HA.small_pt C M H); exact hw]).
  unfold HA.piBound; destruct (P.decide M (HA.SmallAt C M w (interp cval env phi rho e1))) as [ha|hn].
  - apply (P.tg_sigmaPairs_mem M H); [apply (P.tg_positive M H); exact hw|apply ha; exact hw|].
    intros x hx; apply IHe2; exact hw.
  - apply (F.empty_mem_tg C M H).
Qed.
Lemma fieldBound_apps : forall es f w rho,
  (forall a b, f <> EForall a b) -> fieldBound w (mkAppN f es) rho = P.unit C M.
Proof.
  induction es; intros f w rho hf; simpl.
  - destruct f; try reflexivity; exfalso; eapply hf; reflexivity.
  - apply IHes; intros a0 b0; discriminate.
Qed.
Lemma flatD_normal_scoped : forall ops ctx prog,
  WhnfTypeReading cval env phi ops -> forall d kb e kind nf,
  FlatD ops env ctx prog d kb e kind nf -> Scoped d e -> Scoped d nf.
Proof.
  intros ops ctx prog hwh d kb e kind nf hd; induction hd; intro hs.
  - destruct (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) e); [exact (proj1 (hwh dep e w hs H0))|exact hs].
  - pose proof (proj1 (hwh dep e (EForall a b) hs H0)) as hab.
    specialize (IHhd (scoped_open_body dep a b hab)); destruct IHhd as [hnf hnb].
    destruct (abstract1_bounds nf dep 0 hnf ltac:(lia)) as [hf hb].
    destruct hab as [ha hba]; unfold Scoped; simpl in *; split; lia.
  - exact (proj1 (hwh dep e w hs H0)).
Qed.
Definition AccHoleFrame ctx prog d q (r : @HM.FrameRel V) :=
  HM.AgreesOff r (HM.closedHoles d (ctxNumParams ctx) (hiAt ctx (length prog))) /\
  forall i h, nestHoleAt ctx prog i = Some h ->
    q (d-1-i) (nestArity ctx (keyName (holeKey h))-length (keyArgs (holeKey h))).
Lemma accHoleFrame_under : forall ctx prog d q r a,
  hiAt ctx (length prog) <= d -> AccHoleFrame ctx prog d q r ->
  AccHoleFrame ctx prog (S d) (HA.shiftQ q) (HA.underBoth C M H cval env phi r a).
Proof.
  intros ctx prog d q r a hd [hag hq]; split.
  - intros s s' [x [rho [rho' [-> [-> [hr hx]]]]]] [|i] hi; simpl; [reflexivity|].
    apply (hag rho rho' hr i); intro old; apply hi; unfold HM.closedHoles in *; simpl in *; lia.
  - intros i h hh; pose proof (nestHoleAt_bounds ctx prog i h hh) as [hl hi].
    replace (S d-1-i) with (S (d-1-i)) by lia; exact (hq i h hh).
Qed.
Lemma accNoOccurrence_const : forall ctx prog d q r e,
  AccHoleFrame ctx prog d q r -> Scoped d e ->
  nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) e = false ->
  HM.ConstOn cval env phi r (readAt d e).
Proof.
  intros ctx prog d q r e [hag _] [hf hb] ho; eapply HM.constOn_noBVar; [exact hag|].
  eapply HM.readAt_noBVar; eauto.
Qed.
Lemma acc_const_bound : forall w q r e bound,
  HM.ConstOn cval env phi r e -> HA.AccOn C M H cval env phi w q r bound e.
Proof.
  intros w q r e bound he rho rho0 hr x hxw hx; exists E,(fun _ => (0,([],E))); split.
  - apply (F.empty_subset C M H).
  - split; [intros j hj; exfalso; exact (P.not_mem_empty M H j hj)|].
    intros rho' hr' hs; change (x ∈ interp cval env phi rho' e).
    rewrite <- (he rho rho' hr'); exact hx.
Qed.
Lemma acc_bound_congr : forall w q r e bound bound',
  (forall rho, bound rho = bound' rho) -> HA.AccOn C M H cval env phi w q r bound e ->
  HA.AccOn C M H cval env phi w q r bound' e.
Proof.
  intros w q r e bound bound' he ha rho rho0 hr x hxw hx.
  destruct (ha rho rho0 hr x hxw hx) as [bs [g [hb [hg hs]]]]; exists bs,g.
  split; [rewrite <- he; exact hb|auto].
Qed.
Lemma whnf_acc : forall ops d e nf w q r bound,
  WhnfTypeReading cval env phi ops -> Scoped d e -> opWhnf ops env d e = ret nf -> GradedOn cval env phi r d e ->
  HA.AccOn C M H cval env phi w q r bound (readAt d nf) ->
  HA.AccOn C M H cval env phi w q r bound (readAt d e).
Proof.
  intros ops d e nf w q r bound hw hs hr hg ha.
  eapply (HA.accOn_eqOn C M H cval env phi) with (p:=fun rho => TypeAt cval env phi rho d e); [exact hg| |exact ha].
  intros rho ht; exact (proj2 (proj2 (hw d e nf hs hr) rho ht)).
Qed.
Lemma whnf_ptOn : forall ops d e nf r,
  WhnfTypeReading cval env phi ops -> Scoped d e -> opWhnf ops env d e = ret nf -> GradedOn cval env phi r d e ->
  HA.PtOn C M H cval env phi r (readAt d nf) -> HA.PtOn C M H cval env phi r (readAt d e).
Proof.
  intros ops d e nf r hw hs hr hg hp rho rho' hrel hx; destruct (hg rho rho' hrel) as [ht ht'].
  change (P.pt C M ∈ interp cval env phi rho (readAt d e)) in hx.
  change (P.pt C M ∈ interp cval env phi rho' (readAt d e)).
  rewrite (proj2 (proj2 (hw d e nf hs hr) rho ht)) in hx.
  rewrite (proj2 (proj2 (hw d e nf hs hr) rho' ht')); exact (hp rho rho' hrel hx).
Qed.
Lemma graded_pi_underBoth : forall d r a b,
  Scoped d (EForall a b) -> GradedOn cval env phi r d (EForall a b) ->
  GradedOn cval env phi (HA.underBoth C M H cval env phi r (readAt d a)) (S d) (instantiate1 b (EFVar d a) 0).
Proof.
  intros d r a b [hf hb] hg s s' [x [rho [rho' [-> [-> [hr [hx hx']]]]]]].
  destruct (hg rho rho' hr) as [[hw ht] [hw' ht']]; unfold TypeAt,readAt in *; simpl in hf,hb,hw,hw'.
  rewrite (closeN_open_binder b d a 0 ltac:(lia) ltac:(lia)); destruct hw as [_ [_ [hwb htb]]], hw' as [_ [_ [hwb' htb']]].
  split; split; [apply hwb|apply htb|apply hwb'|apply htb']; assumption.
Qed.
Theorem flatD_accessible : forall ops ctx prog,
  WhnfTypeReading cval env phi ops -> forall d kb e kind nf,
  FlatD ops env ctx prog d kb e kind nf -> hiAt ctx (length prog) <= d -> Scoped d e ->
  forall w q r, AccHoleFrame ctx prog d q r -> GradedOn cval env phi r d e ->
  (w <> 0 -> HA.PtFreeOn C M H q r) ->
  HA.AccOn C M H cval env phi w q r (fieldBound w (readAt d nf)) (readAt d e) /\
  (w <> 0 -> HA.PtOn C M H cval env phi r (readAt d e)).
Proof.
  intros ops ctx prog hwh d kb e kind nf hd; induction hd; intros hdepth hscope lev q r hframe hgrade hfree.
  - assert (hconst : HM.ConstOn cval env phi r (readAt dep w)).
    { eapply accNoOccurrence_const; [exact hframe|exact (proj1 (hwh dep e w hscope H0))|exact H1]. }
    split.
    + eapply whnf_acc; [exact hwh|exact hscope|exact H0|exact hgrade|apply acc_const_bound; exact hconst].
    + intros hw; eapply whnf_ptOn; [exact hwh|exact hscope|exact H0|exact hgrade|apply (HA.constOn_ptOn C M H cval env phi); exact hconst].
  - pose proof (proj1 (hwh dep e (EForall a b) hscope H0)) as hscoped.
    pose proof (whnf_graded cval env phi ops dep e (EForall a b) r hwh hscope H0 hgrade) as hgraded.
    assert (hconst : HM.ConstOn cval env phi r (readAt dep a)).
    { eapply accNoOccurrence_const; [exact hframe|destruct hscoped as [hf hb]; unfold Scoped; simpl in *; lia|exact H2]. }
    pose proof (scoped_open_body dep a b hscoped) as hopen.
    pose proof (flatD_normal_scoped ops ctx prog hwh _ _ _ _ _ hd hopen) as hnfs.
    specialize (IHhd ltac:(lia) hopen lev (HA.shiftQ q) (HA.underBoth C M H cval env phi r (readAt dep a))
      (accHoleFrame_under ctx prog dep q r (readAt dep a) hdepth hframe)
      (graded_pi_underBoth dep r a b hscoped hgraded)
      (fun hw => HA.ptFree_underBoth C M H cval env phi q r (readAt dep a) (hfree hw))).
    destruct IHhd as [hacc hpt]; destruct hscoped as [hf hb]; simpl in hf,hb.
    unfold readAt in hacc,hpt; revert hpt hacc.
    rewrite (closeN_open_binder b dep a 0 ltac:(lia) ltac:(lia)); intros hpt hacc.
    assert (ht : HM.FibTyOn cval env phi r (readAt dep a) (closeN dep 1 b)).
    { intros rho rho' hr; destruct (hgraded rho rho' hr) as [[hw _] [hw' _]]; unfold readAt in hw,hw'; simpl in hw,hw'.
      split; [exact (proj2 (proj2 (proj2 hw)))|exact (proj2 (proj2 (proj2 hw')))]. }
    split.
    + eapply whnf_acc; [exact hwh|exact hscope|exact H0|exact hgrade|].
      unfold readAt; simpl. rewrite (closeN_abstract1 nf dep 0 (proj1 hnfs)).
      apply (HA.accOn_pi C M H cval env phi OccChoice); assumption.
    + intros hw; eapply whnf_ptOn; [exact hwh|exact hscope|exact H0|exact hgrade|].
      apply (HA.ptOn_pi C M H cval env phi); [exact hconst|exact ht|apply hpt; exact hw].
  - pose proof (proj1 (hwh dep e w hscope H0)) as hscoped.
    assert (hargs : Forall (HM.ConstOn cval env phi r) (map (readAt dep) (getAppArgs w))).
    { apply Forall_forall; intros ea hea; apply in_map_iff in hea as [a [<- ha]].
      eapply accNoOccurrence_const; [exact hframe| |].
      - pose proof (appArgs_scoped w dep hscoped) as hs; rewrite Forall_forall in hs; exact (hs a ha).
      - rewrite forallb_forall in H4; specialize (H4 a ha); apply negb_true_iff in H4; exact H4. }
    assert (hq : q (dep-1-i) (length (map (readAt dep) (getAppArgs w)))).
    { rewrite length_map; replace (length (getAppArgs w)) with (nestArity ctx (keyName (holeKey h))-length (keyArgs (holeKey h))) by lia.
      exact (proj2 hframe i h H3). }
    split.
    + eapply whnf_acc; [exact hwh|exact hscope|exact H0|exact hgrade|].
      rewrite (readAt_appFn w dep),H2; simpl.
      eapply acc_bound_congr with (bound:=fun _ => P.unit C M).
      * intros rho; symmetry; apply fieldBound_apps; discriminate.
      * apply (HA.accOn_holeApp C M H cval env phi); assumption.
    + intros hw; eapply whnf_ptOn; [exact hwh|exact hscope|exact H0|exact hgrade|].
      rewrite (readAt_appFn w dep),H2; simpl; apply (HA.ptOn_holeApp C M H cval env phi q); [apply hfree; exact hw|exact hq].
Qed.
Theorem nestPos_flat_accessible : forall ops ctx prog fuel dep kb e st kind nf st',
  WhnfTypeReading cval env phi ops ->
  nestPos ops env ctx fuel prog dep kb e st = ret (kind,(nf,st')) -> kindFlat kind = true ->
  hiAt ctx (length prog) <= dep -> Scoped dep e ->
  forall w q r, AccHoleFrame ctx prog dep q r -> GradedOn cval env phi r dep e ->
  (w <> 0 -> HA.PtFreeOn C M H q r) ->
  HA.AccOn C M H cval env phi w q r (fieldBound w (readAt dep nf)) (readAt dep e) /\
  HA.SizeOn C M w r (fieldBound w (readAt dep nf)) /\
  (w <> 0 -> HA.PtOn C M H cval env phi r (readAt dep e)).
Proof.
  intros ops ctx prog fuel dep kb e st kind nf st' hwh hr hk hd hs w q r hframe hg hp.
  pose proof (nestPos_flat_deriv ops env ctx prog fuel dep kb e st kind nf st' hr hk) as hderiv.
  destruct (flatD_accessible ops ctx prog hwh dep kb e kind nf hderiv hd hs w q r hframe hg hp) as [ha hpt].
  split; [exact ha|split; [intros rho rho0 hrel; apply fieldBound_small|exact hpt]].
Qed.
End Reading.
End FlatPositivityAcc.
Print Assumptions FlatPositivityAcc.nestPos_flat_accessible.
