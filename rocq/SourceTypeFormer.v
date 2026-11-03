(** A graded non-point application of a typed former inhabits the exact sort
    found by the source wrapper-backed telescope reader. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceIotaCertificates
  SourceIdentityUnwrap PropRead PropReadInstantiation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypeFormer.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Former.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some(CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Variable (d : nat) (gamma : list Expr) (rho : nat->V).
Hypothesis sat : Sat cv env phi gamma rho.
Let Good := SourceIotaCertificates.Good env m phi d gamma rho.
Lemma unwrap : forall T,
  Good T -> GradedTy cv env phi rho (readAt d T) ->
  Good (PropRead.unwrapIdDefs env 4 T) /\
  GradedTy cv env phi rho (readAt d (PropRead.unwrapIdDefs env 4 T)) /\
  interp cv env phi rho (readAt d T)=interp cv env phi rho (readAt d (PropRead.unwrapIdDefs env 4 T)).
Proof.
  intros T [hf [hc hg]] [hw ht].
  destruct (SourceIdentityUnwrap.bounded env m phi definition_scope 4 d T hf) as [hf' [hsub hsem]].
  destruct (hsem gamma rho hc sat hg hw (IsTy_ne_pt ht)) as [hw' he]; fold cv in he.
  split; [split; [exact hf'|split]|split; [split; [exact hw'|]|exact he]].
  - exact (ctx_sub cv env phi d gamma _ _ hsub hc).
  - exact (leaves_gr_sub cv env phi d _ _ rho hsub hg).
  - rewrite <-he; exact ht.
Qed.
Theorem application : forall args T head u,
  Good T -> GradedTy cv env phi rho (readAt d T) ->
  interp cv env phi rho head ∈ˢ interp cv env phi rho (readAt d T) ->
  Forall Good args -> WellDenoted cv env phi rho (mkAppN head (map (readAt d) args)) ->
  interp cv env phi rho (mkAppN head (map (readAt d) args))<>pt ->
  PropRead.peelPisW env (length args) T=Some(ESort u) ->
  interp cv env phi rho (mkAppN head (map (readAt d) args)) ∈ˢ typeU (Level_eval phi u).
Proof.
  induction args as [|a args ih]; intros T head u hg ht hm hargs hw hn hp.
  - change (Some(PropRead.unwrapIdDefs env 4 T)=Some(ESort u)) in hp.
    injection hp as he; change (PropRead.unwrapIdDefs env 4 T=ESort u) in he.
    destruct (unwrap T hg ht) as [_ [_ hv]]; rewrite he in hv; rewrite hv in hm; exact hm.
  - cbn [length] in hp; rewrite PropReadInstantiation.peel_succ in hp.
    destruct (unwrap T hg ht) as [hgood [hty hread]].
    destruct (PropRead.unwrapIdDefs env 4 T) as [i|i ty|l|c us|f x|D b|A B|D x b|lit|sn i x] eqn:hu; try discriminate.
    inversion hargs as [|? ? hga hrest]; subst.
    rewrite hread in hm.
    change (interp cv env phi rho head ∈ˢ piV (interp cv env phi rho (readAt d A))
      (fun x=>interp cv env phi (push x rho) (closeN d 1 B))) in hm.
    destruct (@SpineModel.wellDenoted_spine_inv V ST cv env phi (map (readAt d) (a::args)) head rho hw)
      as [hwh [hwas hslots]].
    rewrite SpineModel.interp_apps in hn; cbn [map] in hn,hslots,hwas.
    destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hslots hn hm) as [ha [_ [hmem _]]].
    inversion hwas as [|? ? hwa _]; subst.
    destruct hty as [hwT _].
    change (WellDenoted cv env phi rho (EForall (readAt d A) (closeN d 1 B))) in hwT.
    destruct hwT as [hwA [hTA [hwB hTB]]].
    assert (hbread : readAt d (instantiate1 B a 0)=inst0 (closeN d 1 B) (readAt d a)).
    { exact (SourceIotaCertificates.residual_reading env m phi d gamma rho A B a hgood hga). }
    eapply ih with (T:=instantiate1 B a 0) (head:=EApp head (readAt d a)).
    + exact (SourceIotaCertificates.good_instantiate env m phi d gamma rho A B a hgood hga).
    + rewrite hbread; split.
      * apply (proj2 (@WellDenoted_inst0 V ST cv env phi (closeN d 1 B) (readAt d a) rho hwa)); exact (hwB _ ha).
      * rewrite interp_inst0; exact (hTB _ ha).
    + rewrite hbread,interp_inst0; exact hmem.
    + exact hrest.
    + exact hw.
    + rewrite SpineModel.interp_apps; exact hn.
    + exact (PropReadInstantiation.peel_sort_inst env (length args) B a 0 u hp).
Qed.
End Former.
End SourceTypeFormer.
Print Assumptions SourceTypeFormer.application.
