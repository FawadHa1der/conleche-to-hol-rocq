(** Source eta comparison: neutral infer-only membership supplies the right
    function's type; the checked full body type aligns the two fibres. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  SourceBinder IOGrade SourceClaims SourceIO SourceReduction CoreCertificates CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEta.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceBinder.
Section Eta.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Theorem eta : forall d A body b tb D B t,
  CoreCertificates.ioNeutral b=true -> SourceClaims.IO env m phi d b tb ->
  SourceClaims.Red env m phi d tb (EForall D B) -> SourceClaims.DefEq env m phi d D A ->
  SourceClaims.DefEq env m phi (S d) (instantiate1 body (EFVar d A) 0) (EApp b (EFVar d A)) ->
  SourceClaims.Full env m phi (S d) (instantiate1 body (EFVar d A) 0) t ->
  SourceClaims.DefEq env m phi (S d) t (instantiate1 B (EFVar d A) 0) ->
  SourceClaims.DefEq env m phi d (ELam A body) b.
Proof.
  intros d A body b tb D B t hn hi hr heA heb hit het gamma rho hfl hfb hcl hcb hs hgl hgb hwl hwb hnl hnb.
  destruct (proj1 (SourceReduction.frame_lam d A body) hfl) as [hfA [hwbody [hbbody hlbody]]].
  destruct (proj1 (ctx_lam cv env phi d gamma A body) hcl) as [hcA hcbody].
  assert (hgA : LeavesGr cv env phi d A rho) by (intros i ty h; apply (hgl i ty); apply in_app_iff; auto).
  assert (hgbody : LeavesGr cv env phi d body rho) by (intros i ty h; apply (hgl i ty); apply in_app_iff; auto).
  destruct (hi hfb) as [hftb [hsubtb hsemb]].
  pose proof (ctx_sub cv env phi d gamma b tb hsubtb hcb) as hctb.
  pose proof (leaves_gr_sub cv env phi d b tb rho hsubtb hgb) as hgtb.
  pose proof (@IOGrade.neutral_nonpoint_mem V ST cv env phi d b tb rho _ (hsemb gamma rho hcb hs hgb hwb) hn hnb) as hmemtb.
  pose proof (SourceIO.mem_red env m phi d tb (EForall D B) gamma rho _ hr hftb hctb hs hgtb hmemtb) as hmem.
  destruct (hr hftb) as [hfpi [hsubpi _]].
  pose proof (ctx_sub cv env phi d gamma tb (EForall D B) hsubpi hctb) as hcpi.
  pose proof (leaves_gr_sub cv env phi d tb (EForall D B) rho hsubpi hgtb) as hgpi.
  destruct (proj1 (SourceReduction.frame_pi d D B) hfpi) as [hfD [hwB [hbB hlB]]].
  destruct (proj1 (ctx_pi cv env phi d gamma D B) hcpi) as [hcD hcB].
  assert (hgD : LeavesGr cv env phi d D rho) by (intros i ty h; apply (hgpi i ty); apply in_app_iff; auto).
  assert (hgB : LeavesGr cv env phi d B rho) by (intros i ty h; apply (hgpi i ty); apply in_app_iff; auto).
  destruct hmem as [hwpi [htpi hmb]].
  destruct hwpi as [hwD [htD [hwBF htBF]]]; destruct hwl as [hwA [htA _]].
  pose proof (heA gamma rho hfD hfA hcD hcA hs hgD hgA hwD hwA (IsTy_ne_pt htD) (IsTy_ne_pt htA)) as hDA.
  fold cv in hDA.
  pose proof (frame_open d A body hfA hwbody hbbody hlbody) as hfop.
  pose proof (frame_open d A B hfA hwB hbB hlB) as hfBop.
  pose proof (ctx_open cv env phi d gamma A body hcA hcbody hfA hlbody) as hcop.
  pose proof (ctx_open cv env phi d gamma A B hcA hcB hfA hlB) as hcBop.
  destruct (hit hfop) as [hft [hsubt hsemt]].
  pose proof (ctx_sub cv env phi (S d) (readAt d A::gamma) (instantiate1 body (EFVar d A) 0) t hsubt hcop) as hct.
  assert (hopen : readAt (S d) (instantiate1 body (EFVar d A) 0)=closeN d 1 body).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwbody|exact hbbody]. }
  assert (hopenB : readAt (S d) (instantiate1 B (EFVar d A) 0)=closeN d 1 B).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwB|exact hbB]. }
  assert (hfapp : Frame (S d) (EApp b (EFVar d A))).
  { apply SourceReduction.frame_app; split; [apply frame_weaken|apply frame_new]; assumption. }
  assert (hcapp : CtxOkS cv env phi (S d) (readAt d A::gamma) (EApp b (EFVar d A))).
  { apply ctx_app; split; [apply ctx_weaken; [exact hcb|exact (proj2 (proj2 hfb))]|apply ctx_new; assumption]. }
  assert (hbody : forall x, x ∈ˢ interp cv env phi rho (readAt d A) ->
    interp cv env phi (push x rho) (closeN d 1 body)=app (interp cv env phi rho (readAt d b)) x).
  { intros x hx.
    assert (hxD : x ∈ˢ interp cv env phi rho (readAt d D)) by (rewrite hDA; exact hx).
    assert (hsx : Sat cv env phi (readAt d A::gamma) (push x rho)).
    { apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto. }
    pose proof (leaves_gr_open cv env phi d gamma A body rho x hcA hcbody hfA hlbody hgA hgbody (conj hwA htA)) as hgop.
    pose proof (leaves_gr_open cv env phi d gamma A B rho x hcA hcB hfA hlB hgA hgB (conj hwA htA)) as hgBop.
    pose proof (leaves_gr_sub cv env phi (S d) (instantiate1 body (EFVar d A) 0) t (push x rho) hsubt hgop) as hgt.
    destruct (hsemt (readAt d A::gamma) (push x rho) hcop hsx hgop) as [hwop [[hwt htt] hmt]].
    assert (hwBo : WellDenoted cv env phi (push x rho) (readAt (S d) (instantiate1 B (EFVar d A) 0))).
    { rewrite hopenB; exact (hwBF x hxD). }
    assert (htBo : IsTy (interp cv env phi (push x rho) (readAt (S d) (instantiate1 B (EFVar d A) 0)))).
    { rewrite hopenB; exact (htBF x hxD). }
    pose proof (het (readAt d A::gamma) (push x rho) hft hfBop hct hcBop hsx hgt hgBop hwt hwBo (IsTy_ne_pt htt) (IsTy_ne_pt htBo)) as heT.
    rewrite heT in hmt; fold cv in hmt.
    assert (hreadapp : interp cv env phi (push x rho) (readAt (S d) (EApp b (EFVar d A)))=
      app (interp cv env phi rho (readAt d b)) x).
    { change (app (interp cv env phi (push x rho) (readAt (S d) b))
        (interp cv env phi (push x rho) (readAt (S d) (EFVar d A)))=app (interp cv env phi rho (readAt d b)) x).
      rewrite read_new,interp_weaken by exact hfb; reflexivity. }
    assert (hmapp : interp cv env phi (push x rho) (readAt (S d) (EApp b (EFVar d A))) ∈ˢ
      interp cv env phi (push x rho) (readAt (S d) (instantiate1 B (EFVar d A) 0))).
    { rewrite hreadapp,hopenB; exact (@app_mem_piV V ST _ _ _ _ hmb hxD). }
    assert (hwapp : WellDenoted cv env phi (push x rho) (readAt (S d) (EApp b (EFVar d A)))).
    { change (WellDenoted cv env phi (push x rho) (EApp (readAt (S d) b) (readAt (S d) (EFVar d A)))).
      rewrite read_new; eapply SpineModel.wellDenoted_app_typed with
        (A:=interp cv env phi rho (readAt d D)) (B:=fun y=>interp cv env phi (push y rho) (closeN d 1 B)).
      - apply (proj2 (wd_weaken cv env phi d b rho x hfb)); exact hwb.
      - exact I.
      - rewrite interp_weaken by exact hfb; exact hmb.
      - exact hxD.
      - exact htD. }
    assert (hgapp : LeavesGr cv env phi (S d) (EApp b (EFVar d A)) (push x rho)).
    { intros i ty h; apply in_app_iff in h; destruct h as [h|h].
      - exact (leaves_gr_weaken cv env phi d gamma b rho x hcb (proj2 (proj2 hfb)) hgb i ty h).
      - exact (gr_new cv env phi d gamma A rho x hfA hcA hgA (conj hwA htA) i ty h). }
    pose proof (IsTy_eq_of_ne_pt htBo hmt hmapp
      (heb (readAt d A::gamma) (push x rho) hfop hfapp hcop hcapp hsx hgop hgapp hwop hwapp)) as hebody.
    fold cv in hebody; rewrite hopen,hreadapp in hebody; exact hebody. }
  change (lamV (interp cv env phi rho (readAt d A)) (fun x=>interp cv env phi (push x rho) (closeN d 1 body))=
    interp cv env phi rho (readAt d b)).
  rewrite (lamV_congr hbody),<-hDA; exact (lamV_eta hmb htBF).
Qed.
Theorem certificate : forall mode r d A body b,
  verifiedChecks mode=true ->
  (forall d e T, CoreReduction.inferIO r env d e=ret T -> SourceClaims.IO env m phi d e T) ->
  (forall d e T, CoreReduction.infer r env d e=ret T -> SourceClaims.Full env m phi d e T) ->
  (forall d e e', CoreReduction.whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e') ->
  (forall d a b, CoreReduction.defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b) ->
  CoreCertificates.etaCert mode r env d A body b=ret true -> SourceClaims.DefEq env m phi d (ELam A body) b.
Proof.
  intros mode r d A body b hm hio hfull hred heq h; unfold CoreCertificates.etaCert in h.
  destruct (CoreCertificates.ioNeutral b) eqn:hn; try discriminate.
  apply bind_ok in h as [tb [hi h]]; apply bind_ok in h as [wtb [hr h]].
  destruct wtb; try discriminate.
  apply bind_ok in h as [ok [hA h]]; destruct ok; try discriminate.
  apply bind_ok in h as [ok [hb h]]; destruct ok; try discriminate; rewrite hm in h.
  apply bind_ok in h as [bt [hbt ht]].
  eapply eta; [exact hn|apply hio; exact hi|apply hred; exact hr|apply heq; exact hA|
    apply heq; exact hb|apply hfull; exact hbt|apply heq; exact ht].
Qed.
End Eta.
End SourceEta.
Print Assumptions SourceEta.certificate.
