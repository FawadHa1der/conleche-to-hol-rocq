(** A graded recursor application with nonpoint result must have a
    nonpoint major. This value property is the precise condition needed to
    lift the source checker's conditional preparation reduction. It contains
    no syntax or environment and survives later declarations unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims SourceSpines SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module NonpointMajor.
Import MajorPreparation OpenTyping SourceFrame SourceContext.
Section Major.
Context{V:Type}{ST:SetTheory V}.
Definition Law(rv:V)(mi:nat):Prop:=forall xs x,length xs=mi->
  SpineModel.Slots rv(xs++[x])->SpineModel.apps rv(xs++[x])<>pt->x<>pt.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(base:nat->V).
Let cv:=em_cval model.
Theorem preparation:forall r us mi d xs a b,
  Law(interp cv env phi base(EConst r us))mi->length xs=mi->
  SourceClaims.Red env model phi d a b->
  SourceClaims.Red env model phi d(mkAppN(EConst r us)(xs++[a]))(mkAppN(EConst r us)(xs++[b])).
Proof.
  intros r us mi d xs a b hlaw hlen hred hf.
  assert(hfapp:Frame d(EApp(mkAppN(EConst r us)xs)a))by(rewrite mkAppN_app in hf;exact hf).
  apply SourceReduction.frame_app in hfapp as[hff hfa].
  destruct(hred hfa)as[hfb[hsub hsem]].
  split.
  - rewrite mkAppN_app;apply SourceReduction.frame_app;auto.
  - split.
    + rewrite !mkAppN_app;intros l h;apply in_app_iff in h;apply in_app_iff;destruct h;auto.
    + intros gamma rho hc hs hg hw hn.
      assert(hsp:WellDenoted cv env phi rho
        (mkAppN(EConst r us)(map(readAt d)xs++[readAt d a]))).
      { rewrite SourceSpines.reading,map_app in hw;exact hw. }
      destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi
        (map(readAt d)xs++[readAt d a])(EConst r us)rho hsp)as[_[_ hslots]].
      assert(hnsp:SpineModel.apps(interp cv env phi base(EConst r us))
        (map(interp cv env phi rho)(map(readAt d)xs)++[interp cv env phi rho(readAt d a)])<>pt).
      { rewrite SourceSpines.reading,map_app in hn;cbn[map]in hn;
          rewrite SpineModel.interp_apps,map_app in hn;exact hn. }
      rewrite map_app in hslots;cbn[map]in hslots.
      assert(hna:interp cv env phi rho(readAt d a)<>pt).
      { apply(hlaw(map(interp cv env phi rho)(map(readAt d)xs))(interp cv env phi rho(readAt d a)));
        [rewrite !length_map;exact hlen|exact hslots|exact hnsp]. }
      assert(hsuba:LeavesSub a(mkAppN(EConst r us)(xs++[a]))).
      { apply SourceSpines.arg_sub;apply in_or_app;right;simpl;auto. }
      assert(hwa:WellDenoted cv env phi rho(readAt d a)).
      { rewrite mkAppN_app in hw;exact(proj1(proj2 hw)). }
      destruct(hsem gamma rho(ctx_sub cv env phi d gamma _ _ hsuba hc)hs
        (leaves_gr_sub cv env phi d _ _ rho hsuba hg)hwa hna)as[hwb he];fold cv in he,hwb.
      rewrite !mkAppN_app in hw|-*.
      destruct hw as[hwf[_[q[A[B[hslot[ha[hB hty]]]]]]]].
      split.
      * change(WellDenoted cv env phi rho(EApp(readAt d(mkAppN(EConst r us)xs))(readAt d b))).
        split;[exact hwf|split;[exact hwb|exists q,A,B;rewrite <-he;auto]].
      * rewrite(mkAppN_app xs[a](EConst r us)).
        change(app(interp cv env phi rho(readAt d(mkAppN(EConst r us)xs)))(interp cv env phi rho(readAt d a))=
          app(interp cv env phi rho(readAt d(mkAppN(EConst r us)xs)))(interp cv env phi rho(readAt d b))).
        rewrite he;reflexivity.
Qed.
End Major.
End NonpointMajor.
Print Assumptions NonpointMajor.preparation.
