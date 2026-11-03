(** Framed source reductions: structural output invariants accompany the
    existing point-conditional semantic laws. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReduction.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma frame_app : forall d f a, Frame d (EApp f a) <-> Frame d f /\ Frame d a.
Proof.
  intros; unfold Frame,LeavesBounded,WScoped; cbn [wscopedB bvarBound fvarLeaves];
    rewrite andb_true_iff; split.
  - intros [[hf ha] [hb hl]]; split; split; try assumption; split; try lia;
      intros l h; apply hl; apply in_app_iff; auto.
  - intros [[hf [hbf hlf]] [ha [hba hla]]]; split; [auto|split; [lia|]].
    intros l h; apply in_app_iff in h; destruct h; auto.
Qed.
Lemma frame_lam : forall d A b, Frame d (ELam A b) <->
  Frame d A /\ WScoped d b /\ bvarBound b<=1 /\ LeavesBounded b.
Proof.
  intros; unfold Frame,LeavesBounded,WScoped; cbn [wscopedB bvarBound fvarLeaves];
    rewrite andb_true_iff; split.
  - intros [[hA hb] [hbound hl]]; split; [split; [exact hA|split; [lia|]]|split; [exact hb|split; [lia|]]];
      intros l h; apply hl; apply in_app_iff; auto.
  - intros [[hA [hbA hlA]] [hb [hbb hlb]]]; split; [auto|split; [lia|]].
    intros l h; apply in_app_iff in h; destruct h; auto.
Qed.
Lemma frame_pi : forall d A b, Frame d (EForall A b) <->
  Frame d A /\ WScoped d b /\ bvarBound b<=1 /\ LeavesBounded b.
Proof. exact frame_lam. Qed.
Lemma frame_let : forall d A v b, Frame d (ELet A v b) <->
  Frame d A /\ Frame d v /\ WScoped d b /\ bvarBound b<=1 /\ LeavesBounded b.
Proof.
  intros; unfold Frame,LeavesBounded,WScoped; cbn [wscopedB bvarBound fvarLeaves];
    rewrite !andb_true_iff; split.
  - intros [[[hA hv] hb] [hbound hl]]; split.
    + split; [exact hA|split; [lia|intros l h; apply hl; apply in_app_iff; auto]].
    + split.
      * split; [exact hv|split; [lia|intros l h; apply hl; apply in_app_iff; right; apply in_app_iff; auto]].
      * split; [exact hb|split; [lia|intros l h; apply hl; apply in_app_iff; right; apply in_app_iff; auto]].
  - intros [[hA [hbA hlA]] [[hv [hbv hlv]] [hb [hbb hlb]]]].
    split; [auto|split; [lia|]]; intros l h; repeat rewrite in_app_iff in h;
      destruct h as [h|[h|h]]; auto.
Qed.
Section Reductions.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Theorem refl : forall d e, SourceClaims.Red env m phi d e e.
Proof. intros d e hf; split; [exact hf|split; [apply leaves_sub_refl|intros; auto]]. Qed.
Theorem trans : forall d e e' e'',
  SourceClaims.Red env m phi d e e' -> SourceClaims.Red env m phi d e' e'' ->
  SourceClaims.Red env m phi d e e''.
Proof.
  intros d e e' e'' h1 h2 hf; destruct (h1 hf) as [hf' [hs' hh1]].
  destruct (h2 hf') as [hf'' [hs'' hh2]]; split; [exact hf''|split].
  - eapply leaves_sub_trans; eauto.
  - intros gamma rho hc hs hg hw hn.
    destruct (hh1 gamma rho hc hs hg hw hn) as [hw' he].
    pose proof (ctx_sub cv env phi d gamma e e' hs' hc) as hc'.
    pose proof (leaves_gr_sub cv env phi d e e' rho hs' hg) as hg'.
    destruct (hh2 gamma rho hc' hs hg' hw' ltac:(congruence)) as [hw'' he']; split; [exact hw''|congruence].
Qed.
Theorem appFn : forall d f f' a,
  SourceClaims.Red env m phi d f f' -> SourceClaims.Red env m phi d (EApp f a) (EApp f' a).
Proof.
  intros d f f' a hr hf; apply frame_app in hf as [hff hfa].
  destruct (hr hff) as [hff' [hsub hsem]]; split; [apply frame_app; auto|split].
  - intros l h; apply in_app_iff in h; apply in_app_iff; destruct h; auto.
  - intros gamma rho hc hs hg hw hn.
    assert (hsubf : LeavesSub f (EApp f a)) by (intros l h; apply in_app_iff; auto).
    pose proof (ctx_sub cv env phi d gamma (EApp f a) f hsubf hc) as hcf.
    pose proof (leaves_gr_sub cv env phi d (EApp f a) f rho hsubf hg) as hgf.
    assert (hnf : interp cv env phi rho (readAt d f)<>pt).
    { intro he; apply hn; change (app (interp cv env phi rho (readAt d f))
        (interp cv env phi rho (readAt d a))=pt); rewrite he,app_pt; reflexivity. }
    destruct hw as [hwf [hwa [p [A [B [hslot [ha [hp ht]]]]]]]].
    destruct (hsem gamma rho hcf hs hgf hwf hnf) as [hwf' he]; fold cv in he.
    split.
    + change (WellDenoted cv env phi rho (EApp (readAt d f') (readAt d a))).
      cbn [WellDenoted]; split; [exact hwf'|split; [exact hwa|exists p,A,B; rewrite <-he; auto]].
    + change (app (interp cv env phi rho (readAt d f)) (interp cv env phi rho (readAt d a)) =
        app (interp cv env phi rho (readAt d f')) (interp cv env phi rho (readAt d a))); rewrite he; reflexivity.
Qed.
Theorem beta : forall d A body a,
  SourceClaims.Red env m phi d (EApp (ELam A body) a) (instantiate1 body a 0).
Proof.
  intros d A body a hf; apply frame_app in hf as [hfl hfa].
  apply frame_lam in hfl as [hfA [hwb [hbb hlb]]].
  split; [apply frame_instantiate; assumption|split].
  - intros l h; destruct (instantiate_leaves body a 0 l h) as [hb|ha]; apply in_app_iff.
    + left; apply in_app_iff; auto.
    + auto.
  - intros gamma rho hc hs hg hw hn.
    assert (hout : readAt d (instantiate1 body a 0)=inst0 (closeN d 1 body) (readAt d a)).
    { unfold readAt,inst0; apply closeN_instantiate1;
        [apply wscoped_range; exact hwb|exact hbb|exact (proj1 (proj2 hfa))]. }
    rewrite hout; exact (@Red_beta_sound V ST env m phi gamma (readAt d A) (closeN d 1 body) (readAt d a) rho hs hw hn).
Qed.
Theorem zeta : forall d A v body,
  SourceClaims.Red env m phi d (ELet A v body) (instantiate1 body v 0).
Proof.
  intros d A v body hf; apply frame_let in hf as [hfA [hfv [hwb [hbb hlb]]]].
  split; [apply frame_instantiate; assumption|split].
  - intros l h; destruct (instantiate_leaves body v 0 l h) as [hb|hv];
      apply in_app_iff; right; apply in_app_iff; auto.
  - intros gamma rho hc hs hg hw hn.
    assert (hout : readAt d (instantiate1 body v 0)=inst0 (closeN d 1 body) (readAt d v)).
    { unfold readAt,inst0; apply closeN_instantiate1;
        [apply wscoped_range; exact hwb|exact hbb|exact (proj1 (proj2 hfv))]. }
    rewrite hout; exact (@Red_zeta_sound V ST env m phi gamma (readAt d A) (readAt d v) (closeN d 1 body) rho hs hw hn).
Qed.
End Reductions.
End SourceReduction.
Print Assumptions SourceReduction.beta.
Print Assumptions SourceReduction.zeta.
Print Assumptions SourceReduction.trans.
