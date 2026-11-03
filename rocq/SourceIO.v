(** Infer-only source rules with their frame, leaf and context obligations.
    A lambda's unchecked domain comes from the subject's grading; the result
    is hereditary membership, not an assumed ordinary typing judgment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  IOGrade IOSubstitution SourceClaims CoreCertificates CoreInference CoreReduction CoreKnot CoreRigid.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIO.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Inference.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Lemma mem_red : forall d T T' gamma rho v,
  SourceClaims.Red env m phi d T T' -> Frame d T ->
  CtxOkS cv env phi d gamma T -> Sat cv env phi gamma rho -> LeavesGr cv env phi d T rho ->
  IOGrade.IOMem cv env phi (readAt d T) rho v ->
  IOGrade.IOMem cv env phi (readAt d T') rho v.
Proof.
  intros d T T' gamma rho v hr hf hc hs hg [hw [ht hv]].
  destruct (proj2 (proj2 (hr hf)) gamma rho hc hs hg hw (IsTy_ne_pt ht)) as [hw' he].
  fold cv in he; split; [exact hw'|rewrite <-he; auto].
Qed.
Lemma rel_red : forall d T T' gamma rho v,
  SourceClaims.Red env m phi d T T' -> Frame d T ->
  (forall A B, T=EForall A B -> T'=T) ->
  CtxOkS cv env phi d gamma T -> Sat cv env phi gamma rho -> LeavesGr cv env phi d T rho ->
  IOGrade.OpenIORel cv env phi d T rho v -> IOGrade.OpenIORel cv env phi d T' rho v.
Proof.
  intros d T T' gamma rho v hr hf rigid hc hs hg [hp|[hm|hh]].
  - left; exact hp.
  - right; left; eapply mem_red; eauto.
  - destruct (@IOGrade.hered_shape V ST cv env phi (readAt d T) rho v hh) as [A [B he]].
    assert (hshape : exists X Y, T=EForall X Y).
    { destruct T; cbn [readAt closeN] in he; try discriminate; eauto. }
    destruct hshape as [X [Y ht]]; rewrite (rigid X Y ht); right; right; exact hh.
Qed.
Lemma relN_red : forall d e T T' gamma rho v,
  SourceClaims.Red env m phi d T T' -> Frame d T ->
  (forall A B, T=EForall A B -> T'=T) ->
  CtxOkS cv env phi d gamma T -> Sat cv env phi gamma rho -> LeavesGr cv env phi d T rho ->
  IOGrade.OpenIORelN cv env phi d e T rho v -> IOGrade.OpenIORelN cv env phi d e T' rho v.
Proof.
  intros d e T T' gamma rho v hr hf rigid hc hs hg [hrel hn].
  split; [eapply rel_red; eauto|intro hne].
  destruct (hn hne) as [hp|hm]; [left; exact hp|right; eapply mem_red; eauto].
Qed.
Theorem lambda : forall d A body bt,
  SourceClaims.IO env m phi (S d) (instantiate1 body (EFVar d A) 0) bt ->
  SourceClaims.IO env m phi d (ELam A body) (EForall A (abstract1 bt d 0)).
Proof.
  intros d A body bt hbt [hw [hb hl]].
  cbn [WScoped wscopedB] in hw; apply andb_true_iff in hw as [hwA hwb].
  cbn [bvarBound] in hb.
  assert (hbA : bvarBound A=0) by lia.
  assert (hbb : bvarBound body<=1) by lia.
  assert (hsubA : LeavesSub A (ELam A body)) by
    (intros l h; apply in_app_iff; left; exact h).
  assert (hsubB : LeavesSub body (ELam A body)) by
    (intros l h; apply in_app_iff; right; exact h).
  assert (hlA : LeavesBounded A) by (eapply leaves_bounded_sub; eauto).
  assert (hlB : LeavesBounded body) by (eapply leaves_bounded_sub; eauto).
  assert (hfrA : Frame d A) by (split; [exact hwA|auto]).
  pose proof (frame_open d A body hfrA hwb hbb hlB) as hfop.
  destruct (hbt hfop) as [hft [hst hsem]].
  split; [apply frame_inferred_pi; assumption|split].
  - intros [i ty] hi; apply in_app_iff in hi; destruct hi as [hi|hi]; [apply hsubA; exact hi|].
    destruct (abstract_leaves bt d 0 (i,ty) (proj1 hft) hi) as [hit hne].
    destruct (instantiate_leaves body (EFVar d A) 0 (i,ty) (hst (i,ty) hit)) as [hiB|hiA].
    + apply hsubB; exact hiB.
    + cbn [fvarLeaves] in hiA; destruct hiA as [he|hiA].
      * inversion he; subst; contradiction.
      * apply hsubA; exact hiA.
  - intros gamma rho hc hs hg hwe.
    destruct (proj1 (ctx_lam cv env phi d gamma A body) hc) as [hcA hcB].
    pose proof (ctx_open cv env phi d gamma A body hcA hcB hfrA hlB) as hcop.
    pose proof (leaves_gr_sub cv env phi d (ELam A body) A rho hsubA hg) as hgA.
    pose proof (leaves_gr_sub cv env phi d (ELam A body) body rho hsubB hg) as hgB.
    assert (hopen : readAt (S d) (instantiate1 body (EFVar d A) 0) = closeN d 1 body).
    { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwb|exact hbb]. }
    unfold IOGrade.OpenIORelN; split.
    + unfold IOGrade.OpenIORel.
      cbn [readAt closeN]; rewrite (closeN_abstract1 bt d 0) by (apply wscoped_range; exact (proj1 hft)).
      apply IOGrade.lam_rel; [exact hwe|intros x hx].
      cbn [readAt closeN WellDenoted] in hwe; destruct hwe as [hwAT [hAT [hwBody hcod]]].
      assert (hsx : Sat cv env phi (readAt d A::gamma) (push x rho)).
      { apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto. }
      assert (hgop : LeavesGr cv env phi (S d) (instantiate1 body (EFVar d A) 0) (push x rho)).
      { apply (leaves_gr_open cv env phi d gamma A body rho x hcA hcB hfrA hlB hgA hgB); split; assumption. }
      assert (hwop : WellDenoted cv env phi (push x rho)
          (readAt (S d) (instantiate1 body (EFVar d A) 0))).
      { rewrite hopen; exact (hwBody x hx). }
      pose proof (proj1 (hsem (readAt d A::gamma) (push x rho) hcop hsx hgop hwop)) as hi.
      unfold IOGrade.OpenIORel in hi; rewrite hopen in hi; exact hi.
    + cbn [CoreCertificates.ioNeutral getAppFn]; discriminate.
Qed.

Theorem application : forall d f a tf A B,
  SourceClaims.IO env m phi d f tf ->
  SourceClaims.Red env m phi d tf (EForall A B) ->
  (forall X Y, tf=EForall X Y -> EForall A B=tf) ->
  SourceClaims.IO env m phi d (EApp f a) (instantiate1 B a 0).
Proof.
  intros d f a tf A B hi hr rigid [hw [hb hl]].
  cbn [WScoped wscopedB] in hw; apply andb_true_iff in hw as [hwf hwa].
  cbn [bvarBound] in hb.
  assert (hbf : bvarBound f=0) by lia.
  assert (hba : bvarBound a=0) by lia.
  assert (hsubf : LeavesSub f (EApp f a)) by (intros l h; apply in_app_iff; auto).
  assert (hsuba : LeavesSub a (EApp f a)) by (intros l h; apply in_app_iff; auto).
  assert (hlf : LeavesBounded f) by (eapply leaves_bounded_sub; eauto).
  assert (hla : LeavesBounded a) by (eapply leaves_bounded_sub; eauto).
  assert (hff : Frame d f) by (split; [exact hwf|auto]).
  assert (hfa : Frame d a) by (split; [exact hwa|auto]).
  destruct (hi hff) as [hftf [hsubtf hsemf]].
  destruct (hr hftf) as [hft [hsubt hsemt]].
  destruct hft as [hwt [hbt hlt]]; cbn [WScoped wscopedB] in hwt; apply andb_true_iff in hwt as [hwA hwB].
  cbn [bvarBound] in hbt.
  assert (hbB : bvarBound B<=1) by lia.
  assert (hsubB : LeavesSub B (EForall A B)) by (intros l h; apply in_app_iff; auto).
  assert (hlB : LeavesBounded B) by (eapply leaves_bounded_sub; eauto).
  split; [apply frame_instantiate; assumption|split].
  - intros leaf h; destruct (instantiate_leaves B a 0 leaf h) as [hB|ha].
    + apply hsubf,hsubtf,hsubt,hsubB; exact hB.
    + apply hsuba; exact ha.
  - intros gamma rho hc hs hg hwe.
    destruct (proj1 (ctx_app cv env phi d gamma f a) hc) as [hcf hca].
    pose proof (leaves_gr_sub cv env phi d (EApp f a) f rho hsubf hg) as hgf.
    pose proof (ctx_sub cv env phi d gamma f tf hsubtf hcf) as hctf.
    pose proof (leaves_gr_sub cv env phi d f tf rho hsubtf hgf) as hgtf.
    assert (hwfr : WellDenoted cv env phi rho (readAt d f)) by exact (proj1 hwe).
    pose proof (hsemf gamma rho hcf hs hgf hwfr) as hif.
    pose proof (relN_red d f tf (EForall A B) gamma rho _ hr hftf rigid hctf hs hgtf hif) as hif'.
    assert (hout : readAt d (instantiate1 B a 0) = inst0 (closeN d 1 B) (readAt d a)).
    { unfold readAt,inst0; apply closeN_instantiate1; [apply wscoped_range; exact hwB|exact hbB|exact hba]. }
    destruct hif' as [hrel hn]; unfold IOGrade.OpenIORel in hrel.
    unfold IOGrade.OpenIORelN,IOGrade.OpenIORel; rewrite hout; split.
    + apply IOSubstitution.app_rel with (A:=readAt d A); [exact hwe|exact hrel].
    + intro hne; apply IOSubstitution.app_member_or_point with (A:=readAt d A); [exact hwe|].
      apply hn; exact hne.
Qed.

(** This is the actual IO lambda body, not a replacement inference function.
    The callback claim is the induction hypothesis at its recursive call. *)
Theorem lambda_body : forall r d A body bt,
  CoreReduction.infer r env (S d) (instantiate1 body (EFVar d A) 0)=ret bt ->
  SourceClaims.IO env m phi (S d) (instantiate1 body (EFVar d A) 0) bt ->
  CoreInference.inferBodyIO r env d (ELam A body)=ret (EForall A (abstract1 bt d 0)) /\
  SourceClaims.IO env m phi d (ELam A body) (EForall A (abstract1 bt d 0)).
Proof.
  intros r d A body bt hr hs; split.
  - rewrite CoreInference.io_lambda,hr; reflexivity.
  - apply lambda; exact hs.
Qed.
Theorem application_core : forall mode fuel d f a tf A B,
  CoreReduction.inferIO (CoreKnot.pureKnot mode fuel) env d f=ret tf ->
  CoreReduction.whnf (CoreKnot.pureKnot mode fuel) env d tf=ret (EForall A B) ->
  SourceClaims.IO env m phi d f tf -> SourceClaims.Red env m phi d tf (EForall A B) ->
  CoreReduction.inferIO (CoreKnot.pureKnot mode (S fuel)) env d (EApp f a)=ret (instantiate1 B a 0) /\
  SourceClaims.IO env m phi d (EApp f a) (instantiate1 B a 0).
Proof.
  intros mode fuel d f a tf A B hi hw his hrs; split.
  - rewrite CoreKnot.hereditary_io_slot; apply CoreInference.io_application with (tf:=tf) (ty:=A) (b:=B); assumption.
  - apply application with (tf:=tf) (A:=A); [exact his|exact hrs|].
    intros X Y he; rewrite he in hw |- *; exact (CoreRigid.whnf_forall mode fuel env d X Y (EForall A B) hw).
Qed.
Theorem letE : forall d A v body T,
  SourceClaims.IO env m phi d (instantiate1 body v 0) T ->
  SourceClaims.IO env m phi d (ELet A v body) T.
Proof.
  intros d A v body T hi [hw [hb hl]].
  cbn [WScoped wscopedB] in hw; apply andb_true_iff in hw as [hwAv hwb];
    apply andb_true_iff in hwAv as [hwA hwv].
  cbn [bvarBound] in hb.
  assert (hbv : bvarBound v=0) by lia.
  assert (hbb : bvarBound body<=1) by lia.
  assert (hsubv : LeavesSub v (ELet A v body)) by
    (intros l h; apply in_app_iff; right; apply in_app_iff; auto).
  assert (hsubb : LeavesSub body (ELet A v body)) by
    (intros l h; apply in_app_iff; right; apply in_app_iff; auto).
  assert (hlv : LeavesBounded v) by (eapply leaves_bounded_sub; eauto).
  assert (hlb : LeavesBounded body) by (eapply leaves_bounded_sub; eauto).
  assert (hfv : Frame d v) by (split; [exact hwv|auto]).
  assert (hfi : Frame d (instantiate1 body v 0)) by (apply frame_instantiate; assumption).
  assert (hsub : LeavesSub (instantiate1 body v 0) (ELet A v body)).
  { intros l h; destruct (instantiate_leaves body v 0 l h); [apply hsubb|apply hsubv]; assumption. }
  destruct (hi hfi) as [hft [hst hsem]].
  split; [exact hft|split; [eapply leaves_sub_trans; eauto|]].
  intros gamma rho hc hs hg hwe.
  pose proof (ctx_sub cv env phi d gamma (ELet A v body) (instantiate1 body v 0) hsub hc) as hci.
  pose proof (leaves_gr_sub cv env phi d (ELet A v body) (instantiate1 body v 0) rho hsub hg) as hgi.
  assert (hout : readAt d (instantiate1 body v 0) = inst0 (closeN d 1 body) (readAt d v)).
  { unfold readAt,inst0; apply closeN_instantiate1; [apply wscoped_range; exact hwb|exact hbb|exact hbv]. }
  assert (hei : interp cv env phi rho (readAt d (ELet A v body)) =
      interp cv env phi rho (readAt d (instantiate1 body v 0))).
  { rewrite hout; symmetry; apply interp_inst0. }
  assert (hwi : WellDenoted cv env phi rho (readAt d (instantiate1 body v 0))).
  { destruct hwe as [hwv0 hwb0]; rewrite hout; apply (proj2 (@WellDenoted_inst0 V ST cv env phi
      (closeN d 1 body) (readAt d v) rho hwv0)); exact hwb0. }
  pose proof (hsem gamma rho hci hs hgi hwi) as [hrel _].
  fold cv; split; [rewrite hei; exact hrel|cbn [CoreCertificates.ioNeutral getAppFn]; discriminate].
Qed.
Theorem let_core : forall mode fuel d A v body T,
  CoreReduction.inferIO (CoreKnot.pureKnot mode fuel) env d (instantiate1 body v 0)=ret T ->
  SourceClaims.IO env m phi d (instantiate1 body v 0) T ->
  CoreReduction.inferIO (CoreKnot.pureKnot mode (S fuel)) env d (ELet A v body)=ret T /\
  SourceClaims.IO env m phi d (ELet A v body) T.
Proof. intros; split; [rewrite CoreKnot.io_let_calls_io; assumption|apply letE; assumption]. Qed.
End Inference.
End SourceIO.
Print Assumptions SourceIO.lambda.
Print Assumptions SourceIO.lambda_body.
Print Assumptions SourceIO.application_core.
Print Assumptions SourceIO.let_core.
