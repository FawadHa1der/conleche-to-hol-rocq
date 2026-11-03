(** Full-grade source inference establishes grading and ordinary membership.
    The checked argument conversion and source substitution are explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame
  SourceContext SourceClaims SourceReduction CoreInference CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFull.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Inference.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Lemma type_in_sort : forall d e s u gamma rho,
  SourceClaims.Full env m phi d e s -> SourceClaims.Red env m phi d s (ESort u) ->
  Frame d e -> CtxOkS cv env phi d gamma e -> Sat cv env phi gamma rho ->
  LeavesGr cv env phi d e rho ->
  WellDenoted cv env phi rho (readAt d e) /\
  interp cv env phi rho (readAt d e) ∈ˢ typeU (Level_eval phi u).
Proof.
  intros d e s u gamma rho hi hr hf hc hs hg.
  destruct (hi hf) as [hfs [hsub hsem]].
  destruct (hsem gamma rho hc hs hg) as [hwe [[hws hTs] hm]].
  pose proof (ctx_sub cv env phi d gamma e s hsub hc) as hcs.
  pose proof (leaves_gr_sub cv env phi d e s rho hsub hg) as hgs.
  destruct (proj2 (proj2 (hr hfs)) gamma rho hcs hs hgs hws (IsTy_ne_pt hTs)) as [_ he].
  split; [exact hwe|rewrite he in hm; exact hm].
Qed.

Theorem lambda : forall d A body s u bt,
  SourceClaims.Full env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  SourceClaims.Full env m phi (S d) (instantiate1 body (EFVar d A) 0) bt ->
  SourceClaims.Full env m phi d (ELam A body) (EForall A (abstract1 bt d 0)).
Proof.
  intros d A body s u bt hiA hrA hib hf.
  destruct (proj1 (SourceReduction.frame_lam d A body) hf) as [hfA [hwb [hbb hlb]]].
  pose proof (frame_open d A body hfA hwb hbb hlb) as hfop.
  destruct (hib hfop) as [hft [hsubt hsemb]].
  assert (hsubA : LeavesSub A (ELam A body)) by (intros l h; apply in_app_iff; auto).
  assert (hsubb : LeavesSub body (ELam A body)) by (intros l h; apply in_app_iff; auto).
  split; [apply frame_inferred_pi; assumption|split].
  - intros [i ty] h; apply in_app_iff in h; destruct h as [hA|hb]; [apply hsubA; exact hA|].
    destruct (abstract_leaves bt d 0 (i,ty) (proj1 hft) hb) as [hit hne].
    destruct (instantiate_leaves body (EFVar d A) 0 (i,ty) (hsubt (i,ty) hit)) as [hiB|hiA0].
    + apply hsubb; exact hiB.
    + cbn [fvarLeaves] in hiA0; destruct hiA0 as [he|hiA0].
      * inversion he; subst; contradiction.
      * apply hsubA; exact hiA0.
  - intros gamma rho hc hs hg.
    destruct (proj1 (ctx_lam cv env phi d gamma A body) hc) as [hcA hcb].
    pose proof (leaves_gr_sub cv env phi d (ELam A body) A rho hsubA hg) as hgA.
    pose proof (leaves_gr_sub cv env phi d (ELam A body) body rho hsubb hg) as hgb.
    destruct (type_in_sort d A s u gamma rho hiA hrA hfA hcA hs hgA) as [hwA hmA].
    pose proof (IsTy_of_mem_typeU hmA) as hTA.
    pose proof (ctx_open cv env phi d gamma A body hcA hcb hfA hlb) as hcop.
    assert (hopen : readAt (S d) (instantiate1 body (EFVar d A) 0)=closeN d 1 body).
    { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwb|exact hbb]. }
    assert (hbody : forall x, x ∈ˢ interp cv env phi rho (readAt d A) ->
      WellDenoted cv env phi (push x rho) (closeN d 1 body) /\
      GradedTy cv env phi (push x rho) (readAt (S d) bt) /\
      interp cv env phi (push x rho) (closeN d 1 body) ∈ˢ interp cv env phi (push x rho) (readAt (S d) bt)).
    { intros x hx; rewrite <-hopen; apply (hsemb (readAt d A::gamma) (push x rho)); [exact hcop| |].
      - apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto.
      - apply (leaves_gr_open cv env phi d gamma A body rho x hcA hcb hfA hlb hgA hgb); split; assumption. }
    assert (hPi : readAt d (EForall A (abstract1 bt d 0)) = EForall (readAt d A) (readAt (S d) bt)).
    { unfold readAt; cbn [closeN]; rewrite closeN_abstract1; [reflexivity|apply wscoped_range; exact (proj1 hft)]. }
    fold cv; rewrite hPi; split.
    + change (WellDenoted cv env phi rho (ELam (readAt d A) (closeN d 1 body))).
      cbn [WellDenoted]; split; [exact hwA|split; [exact hTA|split]].
      * intros x hx; exact (proj1 (hbody x hx)).
      * exists (fun x => interp cv env phi (push x rho) (readAt (S d) bt)); split; intros x hx;
          destruct (hbody x hx) as [hwe [[hwT hT] hm]]; assumption.
    + split.
      * split.
        -- cbn [WellDenoted]; split; [exact hwA|split; [exact hTA|split]];
             intros x hx; destruct (hbody x hx) as [hwe [[hwT hT] hm]]; assumption.
        -- apply IsTy_piV.
      * apply lamV_mem; intros x hx; destruct (hbody x hx) as [hwe [[hwT hT] hm]]; assumption.
Qed.
Theorem application : forall d f a tf A B ta,
  SourceClaims.Full env m phi d f tf ->
  SourceClaims.Red env m phi d tf (EForall A B) ->
  SourceClaims.Full env m phi d a ta -> SourceClaims.DefEq env m phi d ta A ->
  SourceClaims.Full env m phi d (EApp f a) (instantiate1 B a 0).
Proof.
  intros d f a tf A B ta hif hr hia heq hf.
  destruct (proj1 (SourceReduction.frame_app d f a) hf) as [hff hfa].
  destruct (hif hff) as [hftf [hsubtf hsemf]].
  destruct (hr hftf) as [hft [hsubt hsemt]].
  destruct (hia hfa) as [hfta [hsubta hsema]].
  destruct (proj1 (SourceReduction.frame_pi d A B) hft) as [hfA [hwB [hbB hlB]]].
  assert (hsubf : LeavesSub f (EApp f a)) by (intros l h; apply in_app_iff; auto).
  assert (hsuba : LeavesSub a (EApp f a)) by (intros l h; apply in_app_iff; auto).
  assert (hsubB : LeavesSub B (EForall A B)) by (intros l h; apply in_app_iff; auto).
  assert (hsubA : LeavesSub A (EApp f a)).
  { intros l h; apply hsubf,hsubtf,hsubt; apply in_app_iff; auto. }
  split; [apply frame_instantiate; assumption|split].
  - intros l h; destruct (instantiate_leaves B a 0 l h) as [hB|ha].
    + apply hsubf,hsubtf,hsubt,hsubB; exact hB.
    + apply hsuba; exact ha.
  - intros gamma rho hc hs hg.
    destruct (proj1 (ctx_app cv env phi d gamma f a) hc) as [hcf hca].
    pose proof (leaves_gr_sub cv env phi d (EApp f a) f rho hsubf hg) as hgf.
    pose proof (leaves_gr_sub cv env phi d (EApp f a) a rho hsuba hg) as hga.
    pose proof (ctx_sub cv env phi d gamma f tf hsubtf hcf) as hctf.
    pose proof (leaves_gr_sub cv env phi d f tf rho hsubtf hgf) as hgtf.
    destruct (hsemf gamma rho hcf hs hgf) as [hwf [[hwtf hTtf] hmf]].
    destruct (hsemt gamma rho hctf hs hgtf hwtf (IsTy_ne_pt hTtf)) as [hwpi hpi].
    rewrite hpi in hmf; fold cv in hmf.
    change (WellDenoted cv env phi rho (EForall (readAt d A) (closeN d 1 B))) in hwpi.
    cbn [WellDenoted] in hwpi; destruct hwpi as [hwA [hTA [hwB0 hTB]]].
    destruct (hsema gamma rho hca hs hga) as [hwa [[hwta hTta] hma]].
    pose proof (ctx_sub cv env phi d gamma a ta hsubta hca) as hcta.
    pose proof (leaves_gr_sub cv env phi d a ta rho hsubta hga) as hgta.
    pose proof (ctx_sub cv env phi d gamma (EApp f a) A hsubA hc) as hcA.
    pose proof (leaves_gr_sub cv env phi d (EApp f a) A rho hsubA hg) as hgA.
    pose proof (heq gamma rho hfta hfA hcta hcA hs hgta hgA hwta hwA (IsTy_ne_pt hTta) (IsTy_ne_pt hTA)) as hta.
    rewrite hta in hma; fold cv in hma.
    assert (hout : readAt d (instantiate1 B a 0)=inst0 (closeN d 1 B) (readAt d a)).
    { unfold readAt,inst0; apply closeN_instantiate1;
        [apply wscoped_range; exact hwB|exact hbB|exact (proj1 (proj2 hfa))]. }
    fold cv; rewrite hout; split.
    + apply SpineModel.wellDenoted_app_typed with
        (A:=interp cv env phi rho (readAt d A))
        (B:=fun x => interp cv env phi (push x rho) (closeN d 1 B)); assumption.
    + split.
      * split.
        -- apply (proj2 (@WellDenoted_inst0 V ST cv env phi (closeN d 1 B) (readAt d a) rho hwa));
             exact (hwB0 _ hma).
        -- rewrite interp_inst0; exact (hTB _ hma).
      * rewrite interp_inst0; exact (@app_mem_piV V ST _ _ _ _ hmf hma).
Qed.
Theorem pi : forall d A body s t u v,
  SourceClaims.Full env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  SourceClaims.Full env m phi (S d) (instantiate1 body (EFVar d A) 0) t ->
  SourceClaims.Red env m phi (S d) t (ESort v) ->
  SourceClaims.Full env m phi d (EForall A body) (ESort (LIMax u v)).
Proof.
  intros d A body s t u v hiA hrA hib hrb hf.
  destruct (proj1 (SourceReduction.frame_pi d A body) hf) as [hfA [hwb [hbb hlb]]].
  pose proof (frame_open d A body hfA hwb hbb hlb) as hfop.
  assert (hsubA : LeavesSub A (EForall A body)) by (intros l h; apply in_app_iff; auto).
  assert (hsubb : LeavesSub body (EForall A body)) by (intros l h; apply in_app_iff; auto).
  split; [split; [reflexivity|split; [reflexivity|intros l h; contradiction]]|].
  split; [intros l h; contradiction|intros gamma rho hc hs hg].
  destruct (proj1 (ctx_pi cv env phi d gamma A body) hc) as [hcA hcb].
  pose proof (leaves_gr_sub cv env phi d (EForall A body) A rho hsubA hg) as hgA.
  pose proof (leaves_gr_sub cv env phi d (EForall A body) body rho hsubb hg) as hgb.
  destruct (type_in_sort d A s u gamma rho hiA hrA hfA hcA hs hgA) as [hwA hmA].
  pose proof (IsTy_of_mem_typeU hmA) as hTA.
  pose proof (ctx_open cv env phi d gamma A body hcA hcb hfA hlb) as hcop.
  assert (hopen : readAt (S d) (instantiate1 body (EFVar d A) 0)=closeN d 1 body).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwb|exact hbb]. }
  assert (hbody : forall x, x ∈ˢ interp cv env phi rho (readAt d A) ->
    WellDenoted cv env phi (push x rho) (closeN d 1 body) /\
    interp cv env phi (push x rho) (closeN d 1 body) ∈ˢ typeU (Level_eval phi v)).
  { intros x hx; rewrite <-hopen.
    apply (type_in_sort (S d) (instantiate1 body (EFVar d A) 0) t v
      (readAt d A::gamma) (push x rho) hib hrb hfop hcop).
    - apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto.
    - apply (leaves_gr_open cv env phi d gamma A body rho x hcA hcb hfA hlb hgA hgb); split; assumption. }
  fold cv; split.
  - change (WellDenoted cv env phi rho (EForall (readAt d A) (closeN d 1 body))).
    cbn [WellDenoted]; split; [exact hwA|split; [exact hTA|split]].
    + intros x hx; exact (proj1 (hbody x hx)).
    + intros x hx; exact (IsTy_of_mem_typeU (proj2 (hbody x hx))).
  - split; [split; [exact I|apply IsTy_typeU]|].
    apply piV_mem_typeU; [exact hmA|intros x hx; exact (proj2 (hbody x hx))].
Qed.

Theorem letE : forall d A value body tv T,
  SourceClaims.Full env m phi d value tv ->
  SourceClaims.Full env m phi d (instantiate1 body value 0) T ->
  SourceClaims.Full env m phi d (ELet A value body) T.
Proof.
  intros d A value body tv T hiv hib hf.
  destruct (proj1 (SourceReduction.frame_let d A value body) hf) as [hfA [hfv [hwb [hbb hlb]]]].
  pose proof (frame_instantiate d body value hwb hbb hlb hfv) as hfi.
  destruct (hiv hfv) as [hftv [hsubtv hsemv]].
  destruct (hib hfi) as [hft [hsubt hsemb]].
  assert (hsubv : LeavesSub value (ELet A value body)) by
    (intros l h; apply in_app_iff; right; apply in_app_iff; auto).
  assert (hsubi : LeavesSub (instantiate1 body value 0) (ELet A value body)).
  { intros l h; destruct (instantiate_leaves body value 0 l h) as [hb|hv];
      apply in_app_iff; right; apply in_app_iff; auto. }
  split; [exact hft|split; [eapply leaves_sub_trans; eauto|]].
  intros gamma rho hc hs hg.
  pose proof (ctx_sub cv env phi d gamma (ELet A value body) value hsubv hc) as hcv.
  pose proof (ctx_sub cv env phi d gamma (ELet A value body) (instantiate1 body value 0) hsubi hc) as hci.
  pose proof (leaves_gr_sub cv env phi d (ELet A value body) value rho hsubv hg) as hgv.
  pose proof (leaves_gr_sub cv env phi d (ELet A value body) (instantiate1 body value 0) rho hsubi hg) as hgi.
  destruct (hsemv gamma rho hcv hs hgv) as [hwv _].
  destruct (hsemb gamma rho hci hs hgi) as [hwi [hTy hm]].
  assert (hout : readAt d (instantiate1 body value 0)=inst0 (closeN d 1 body) (readAt d value)).
  { unfold readAt,inst0; apply closeN_instantiate1;
      [apply wscoped_range; exact hwb|exact hbb|exact (proj1 (proj2 hfv))]. }
  fold cv in hwi,hm |- *; rewrite hout in hwi,hm.
  split.
  - split; [exact hwv|apply (proj1 (@WellDenoted_inst0 V ST cv env phi
      (closeN d 1 body) (readAt d value) rho hwv)); exact hwi].
  - split; [exact hTy|rewrite interp_inst0 in hm; exact hm].
Qed.
Theorem application_body : forall r d f a tf A B ta,
  CoreReduction.infer r env d f=ret tf -> CoreReduction.whnf r env d tf=ret (EForall A B) ->
  CoreReduction.infer r env d a=ret ta -> CoreInference.defeqArg r env d a ta A=ret true ->
  SourceClaims.Full env m phi d f tf -> SourceClaims.Red env m phi d tf (EForall A B) ->
  SourceClaims.Full env m phi d a ta -> SourceClaims.DefEq env m phi d ta A ->
  CoreInference.inferBody r env d (EApp f a)=ret (instantiate1 B a 0) /\
  SourceClaims.Full env m phi d (EApp f a) (instantiate1 B a 0).
Proof.
  intros; split; [eapply CoreInference.full_application; eauto|eapply application; eauto].
Qed.
Theorem lambda_body : forall r d A body s u bt,
  CoreReduction.infer r env d A=ret s -> CoreReduction.ensureSort r env d s=ret u ->
  CoreReduction.infer r env (S d) (instantiate1 body (EFVar d A) 0)=ret bt ->
  SourceClaims.Full env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  SourceClaims.Full env m phi (S d) (instantiate1 body (EFVar d A) 0) bt ->
  CoreInference.inferBody r env d (ELam A body)=ret (EForall A (abstract1 bt d 0)) /\
  SourceClaims.Full env m phi d (ELam A body) (EForall A (abstract1 bt d 0)).
Proof.
  intros r d A body s u bt hA hu hb hs hr ht; split.
  - unfold CoreInference.inferBody,CoreInference.body; rewrite hA; cbn [bind ret];
      rewrite hu; cbn [bind ret]; rewrite hb; reflexivity.
  - eapply lambda; eauto.
Qed.
Theorem pi_body : forall full r d A body s t u v,
  CoreReduction.infer r env d A=ret s -> CoreReduction.ensureSort r env d s=ret u ->
  CoreReduction.infer r env (S d) (instantiate1 body (EFVar d A) 0)=ret t ->
  CoreReduction.ensureSort r env (S d) t=ret v ->
  SourceClaims.Full env m phi d A s -> SourceClaims.Red env m phi d s (ESort u) ->
  SourceClaims.Full env m phi (S d) (instantiate1 body (EFVar d A) 0) t ->
  SourceClaims.Red env m phi (S d) t (ESort v) ->
  CoreInference.body full r env d (EForall A body)=ret (ESort (LIMax u v)) /\
  SourceClaims.Full env m phi d (EForall A body) (ESort (LIMax u v)).
Proof.
  intros full r d A body s t u v hA hu hb hv hs hr ht hvsem; split.
  - unfold CoreInference.body; rewrite hA; cbn [bind ret]; rewrite hu; cbn [bind ret];
      rewrite hb; cbn [bind ret]; rewrite hv; reflexivity.
  - eapply pi; eauto.
Qed.
Theorem let_body : forall r d A value body s u tv T,
  CoreReduction.infer r env d A=ret s -> CoreReduction.ensureSort r env d s=ret u ->
  CoreReduction.infer r env d value=ret tv -> CoreReduction.defeq r env d tv A=ret true ->
  CoreReduction.infer r env d (instantiate1 body value 0)=ret T ->
  SourceClaims.Full env m phi d value tv ->
  SourceClaims.Full env m phi d (instantiate1 body value 0) T ->
  CoreInference.inferBody r env d (ELet A value body)=ret T /\
  SourceClaims.Full env m phi d (ELet A value body) T.
Proof.
  intros r d A value body s u tv T hA hu hv he hb hvs hbs; split.
  - unfold CoreInference.inferBody,CoreInference.body; rewrite hA; cbn [bind ret];
      rewrite hu; cbn [bind ret]; rewrite hv; cbn [bind ret]; rewrite he; cbn [bind ret guard]; exact hb.
  - eapply letE; eauto.
Qed.
End Inference.
End SourceFull.
Print Assumptions SourceFull.application.
Print Assumptions SourceFull.application_body.
Print Assumptions SourceFull.lambda.
Print Assumptions SourceFull.pi.
Print Assumptions SourceFull.letE.
