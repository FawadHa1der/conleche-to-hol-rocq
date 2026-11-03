(** Argument congruence when the enclosing typed computation forces its
    argument off the proof point. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall MajorPreparation OpenTyping
  SourceFrame SourceContext SourceClaims SourceReduction.
Unset Implicit Arguments.
Module SourceArgumentReduction.
Import BlockInstallation MajorPreparation OpenTyping SourceFrame SourceContext.
Section Congruence.
Context {V : Type} `{ST:SetTheory V}.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Let cv:=em_cval m.
Theorem arg : forall d f a b,
  SourceClaims.Red env m phi d a b ->
  (forall gamma rho,CtxOkS cv env phi d gamma(EApp f a) ->Sat cv env phi gamma rho ->
    LeavesGr cv env phi d(EApp f a)rho ->WellDenoted cv env phi rho(readAt d(EApp f a)) ->
    interp cv env phi rho(readAt d(EApp f a))<>pt ->interp cv env phi rho(readAt d a)<>pt) ->
  SourceClaims.Red env m phi d(EApp f a)(EApp f b).
Proof.
  intros d f a b hr nonpoint hf;apply SourceReduction.frame_app in hf as[hff hfa].
  destruct(hr hfa)as[hfb[hsub hsem]].
  split;[apply SourceReduction.frame_app;auto|split].
  - intros l hl;apply in_app_iff in hl;apply in_app_iff;destruct hl;auto.
  - intros gamma rho hc hs hg hw hn.
    assert(hsuba:LeavesSub a(EApp f a))by(intros l hl;apply in_app_iff;auto).
    destruct(hsem gamma rho(ctx_sub cv env phi d gamma(EApp f a)a hsuba hc)hs
      (leaves_gr_sub cv env phi d(EApp f a)a rho hsuba hg)(proj1(proj2 hw))
      (nonpoint gamma rho hc hs hg hw hn))as[hwb he].
    change(interp cv env phi rho(readAt d a)=interp cv env phi rho(readAt d b))in he.
    destruct hw as[hwf[_[p[A[B[hh[ha[hp ht]]]]]]]];split.
    + change(WellDenoted cv env phi rho(EApp(readAt d f)(readAt d b))).
      split;[exact hwf|split;[exact hwb|exists p,A,B;rewrite <-he;auto]].
    + change(app(interp cv env phi rho(readAt d f))(interp cv env phi rho(readAt d a))=
        app(interp cv env phi rho(readAt d f))(interp cv env phi rho(readAt d b))).
      rewrite he;reflexivity.
Qed.
End Congruence.
End SourceArgumentReduction.
Print Assumptions SourceArgumentReduction.arg.
