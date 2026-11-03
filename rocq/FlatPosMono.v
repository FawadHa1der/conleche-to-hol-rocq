(** Successful ordinary positivity runs imply monotonicity of their actual
    closed readings. The only checker-operation premise is whnf preservation
    of scoped type readings, stated explicitly; it is not an inductive-model
    or monotonicity premise. Nested containers use a separate LFP argument. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping HoleMono FlatPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module FlatPositivityMono.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping HoleMonotonicity FlatPositivity.
Definition Scoped d e := fvarRange e <= d /\ bvarBound e = 0.
Lemma nestHoleAt_bounds : forall ctx prog i h,
  nestHoleAt ctx prog i = Some h -> ctxNumParams ctx <= i /\ i < hiAt ctx (length prog).
Proof.
  intros ctx prog i h hh; unfold nestHoleAt in hh.
  destruct (ctxNumParams ctx <=? i) eqn:hi; [apply Nat.leb_le in hi|discriminate].
  assert (hb : i-ctxNumParams ctx < length (rootHoles ctx++rev prog)).
  { apply nth_error_Some; rewrite hh; discriminate. }
  unfold rootHoles in hb; rewrite length_app,length_map,length_rev in hb; unfold hiAt; lia.
Qed.
Lemma appArgs_scoped : forall e d, Scoped d e -> Forall (Scoped d) (getAppArgs e).
Proof.
  induction e; intros d he; try constructor. simpl in *; unfold Scoped in he; simpl in he.
  apply Forall_app; split.
  - apply IHe1; unfold Scoped; lia.
  - constructor; [unfold Scoped; lia|constructor].
Qed.
Lemma closeN_mkAppN : forall es f d k,
  closeN d k (mkAppN f es) = mkAppN (closeN d k f) (map (closeN d k) es).
Proof. induction es; intros; simpl; [reflexivity|apply IHes]. Qed.
Lemma readAt_appFn : forall e d,
  readAt d e = mkAppN (readAt d (getAppFn e)) (map (readAt d) (getAppArgs e)).
Proof. intros; unfold readAt; rewrite <- closeN_mkAppN,mkAppN_getApp; reflexivity. Qed.
Lemma scoped_open_body : forall d a b, Scoped d (EForall a b) ->
  Scoped (S d) (instantiate1 b (EFVar d a) 0).
Proof.
  intros d a b [hf hb]; simpl in hf,hb; unfold Scoped; split.
  - apply fvarRange_instantiate1_bound; simpl; lia.
  - pose proof (bvarBound_instantiate1 b (EFVar d a) 0 eq_refl ltac:(lia)); lia.
Qed.

Section Semantics.
Context {V : Type} `{ST : SetTheory V}.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition TypeAt rho d e := WellDenoted cval env phi rho (readAt d e) /\
  IsTy (interp cval env phi rho (readAt d e)).
Definition GradedOn (r : FrameRel) d e := forall rho rho', r rho rho' -> TypeAt rho d e /\ TypeAt rho' d e.
Definition WhnfTypeReading (ops : CheckerOps) := forall d e w,
  Scoped d e -> opWhnf ops env d e = ret w -> Scoped d w /\
  forall rho, TypeAt rho d e -> TypeAt rho d w /\
    interp cval env phi rho (readAt d e) = interp cval env phi rho (readAt d w).
Definition HoleFrame ctx prog d (r : FrameRel) :=
  AgreesOff r (closedHoles d (ctxNumParams ctx) (hiAt ctx (length prog))) /\
  forall i h, nestHoleAt ctx prog i = Some h ->
    HoleOn r (d-1-i) (nestArity ctx (keyName (holeKey h))-length (keyArgs (holeKey h))).
Lemma holeFrame_under : forall ctx prog d r a,
  hiAt ctx (length prog) <= d -> HoleFrame ctx prog d r ->
  HoleFrame ctx prog (S d) (under cval env phi r a).
Proof.
  intros ctx prog d r a hd [hag hh]; split.
  - intros s s' [x [rho [rho' [-> [-> [hr hx]]]]]] [|i] hi; simpl; [reflexivity|].
    apply (hag rho rho' hr i); intro old; apply hi.
    unfold closedHoles in *; simpl in *; lia.
  - intros i h hfind. pose proof (nestHoleAt_bounds ctx prog i h hfind) as [hl hi].
    replace (S d-1-i) with (S (d-1-i)) by lia.
    apply holeOn_under; exact (hh i h hfind).
Qed.
Lemma whnf_graded : forall ops d e w r,
  WhnfTypeReading ops -> Scoped d e -> opWhnf ops env d e = ret w -> GradedOn r d e ->
  GradedOn r d w.
Proof.
  intros ops d e w r hwh hs hw hg rho rho' hr; destruct (hg rho rho' hr) as [ht ht'].
  split; [exact (proj1 (proj2 (hwh d e w hs hw) rho ht))|exact (proj1 (proj2 (hwh d e w hs hw) rho' ht'))].
Qed.
Lemma whnf_mono : forall ops d e w r,
  WhnfTypeReading ops -> Scoped d e -> opWhnf ops env d e = ret w -> GradedOn r d e ->
  MonoOn cval env phi r (readAt d w) -> MonoOn cval env phi r (readAt d e).
Proof.
  intros ops d e w r hwh hs hw hg hm.
  eapply monoOn_eqOn with (q := fun rho => TypeAt rho d e); [exact hg| |exact hm].
  intros rho ht; exact (proj2 (proj2 (hwh d e w hs hw) rho ht)).
Qed.
Lemma noOccurrence_const : forall ctx prog d r e,
  HoleFrame ctx prog d r -> Scoped d e ->
  nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) e = false ->
  ConstOn cval env phi r (readAt d e).
Proof.
  intros ctx prog d r e [ha hh] [hf hb] ho; eapply constOn_noBVar; [exact ha|].
  eapply readAt_noBVar; eauto.
Qed.
Lemma graded_pi_body : forall d r a b,
  Scoped d (EForall a b) -> GradedOn r d (EForall a b) -> ConstOn cval env phi r (readAt d a) ->
  GradedOn (under cval env phi r (readAt d a)) (S d) (instantiate1 b (EFVar d a) 0).
Proof.
  intros d r a b [hf hb] hg ha s s' [x [rho [rho' [-> [-> [hr hx]]]]]].
  destruct (hg rho rho' hr) as [[hw ht] [hw' ht']].
  assert (hx' : x ∈ˢ interp cval env phi rho' (readAt d a)) by (rewrite <- (ha rho rho' hr); exact hx).
  unfold TypeAt,readAt in *; simpl in hf,hb,hw,hw'.
  rewrite (closeN_open_binder b d a 0 ltac:(lia) ltac:(lia)).
  destruct hw as [hwa [hta [hwb htb]]], hw' as [hwa' [hta' [hwb' htb']]].
  split; split; [apply hwb|apply htb|apply hwb'|apply htb']; assumption.
Qed.
Theorem flatD_mono : forall ops ctx prog,
  WhnfTypeReading ops -> forall d kb e kind nf,
  FlatD ops env ctx prog d kb e kind nf ->
  hiAt ctx (length prog) <= d -> Scoped d e ->
  forall r, HoleFrame ctx prog d r -> GradedOn r d e -> MonoOn cval env phi r (readAt d e).
Proof.
  intros ops ctx prog hwh d kb e kind nf hd; induction hd; intros hdepth hscope r hframe hgrade.
  - eapply whnf_mono; [exact hwh|exact hscope|exact H|exact hgrade|].
    apply constOn_mono; eapply noOccurrence_const; [exact hframe|exact (proj1 (hwh dep e w hscope H))|exact H0].
  - pose proof (proj1 (hwh dep e (EForall a b) hscope H)) as hscoped.
    pose proof (whnf_graded ops dep e (EForall a b) r hwh hscope H hgrade) as hgraded.
    assert (hconst : ConstOn cval env phi r (readAt dep a)).
    { eapply noOccurrence_const; [exact hframe|destruct hscoped as [hf hb]; unfold Scoped; simpl in *; lia|exact H1]. }
    pose proof (IHhd ltac:(lia) (scoped_open_body dep a b hscoped)
      (under cval env phi r (readAt dep a))
      (holeFrame_under ctx prog dep r (readAt dep a) hdepth hframe)
      (graded_pi_body dep r a b hscoped hgraded hconst)) as hbody.
    destruct hscoped as [hf hb]; simpl in hf,hb.
    unfold readAt in hbody; rewrite (closeN_open_binder b dep a 0 ltac:(lia) ltac:(lia)) in hbody.
    eapply whnf_mono; [exact hwh|exact hscope|exact H|exact hgrade|].
    unfold readAt; simpl; apply monoOn_pi; [exact hconst|exact hbody|].
    intros rho rho' hr; destruct (hgraded rho rho' hr) as [[hw ht] [hw' ht']].
    unfold readAt in hw,hw'; simpl in hw,hw'.
    split; [exact (proj2 (proj2 (proj2 hw)))|exact (proj2 (proj2 (proj2 hw')))].
  - pose proof (proj1 (hwh dep e w hscope H)) as hscoped.
    eapply whnf_mono; [exact hwh|exact hscope|exact H|exact hgrade|].
    rewrite (readAt_appFn w dep),H1; simpl.
    apply monoOn_holeApp.
    + rewrite length_map. replace (length (getAppArgs w)) with
        (nestArity ctx (keyName (holeKey h))-length (keyArgs (holeKey h))) by lia.
      exact (proj2 hframe i h H2).
    + apply Forall_forall; intros ea hea; apply in_map_iff in hea as [a [<- ha]].
      eapply noOccurrence_const; [exact hframe| |].
      * pose proof (appArgs_scoped w dep hscoped) as hs; rewrite Forall_forall in hs; exact (hs a ha).
      * rewrite forallb_forall in H3; specialize (H3 a ha); apply negb_true_iff in H3; exact H3.
Qed.
Theorem nestPos_flat_mono : forall ops ctx prog fuel dep kb e st kind nf st',
  WhnfTypeReading ops ->
  nestPos ops env ctx fuel prog dep kb e st = ret (kind,(nf,st')) -> kindFlat kind = true ->
  hiAt ctx (length prog) <= dep -> Scoped dep e ->
  forall r, HoleFrame ctx prog dep r -> GradedOn r dep e -> MonoOn cval env phi r (readAt dep e).
Proof.
  intros ops ctx prog fuel dep kb e st kind nf st' hwh hrun hk hd hs r hr hg.
  eapply flatD_mono; [exact hwh|eapply nestPos_flat_deriv; eauto|exact hd|exact hs|exact hr|exact hg].
Qed.
End Semantics.
End FlatPositivityMono.
Print Assumptions FlatPositivityMono.nestPos_flat_mono.
