(** Reducing an argument to a separately typed result. The argument may
    live in Prop: equality there follows from its common type, while the
    non-point branch uses the source reduction claim. Native literal
    reduction uses this to normalize operands without assuming strictness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel SpineModel
  OpenTyping SourceFrame SourceContext SourceClaims SourceReduction.
Unset Implicit Arguments.
Module SourceArgument.
Import OpenTyping SourceFrame SourceContext.
Section Argument.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Theorem reduction : forall d f a a' A B,
  SourceClaims.Full env m phi d f (EForall A B) ->
  SourceClaims.Full env m phi d a' A -> SourceClaims.Red env m phi d a a' ->
  SourceClaims.Red env m phi d (EApp f a) (EApp f a').
Proof.
  intros d f a a' A B hif hia hr hf.
  destruct (proj1 (SourceReduction.frame_app d f a) hf) as [hff hfa].
  destruct (hr hfa) as [hfa' [hsub hsem]].
  split; [apply SourceReduction.frame_app; auto|split].
  - intros l h; apply in_app_iff in h; apply in_app_iff; destruct h as [h|h]; [left; exact h|right; apply hsub; exact h].
  - intros gamma rho hc hs hg hw hn.
    destruct (proj1 (ctx_app cv env phi d gamma f a) hc) as [hcf hca].
    assert (hgf : LeavesGr cv env phi d f rho) by (intros i ty hi; apply (hg i ty); apply in_app_iff; auto).
    assert (hga : LeavesGr cv env phi d a rho) by (intros i ty hi; apply (hg i ty); apply in_app_iff; auto).
    pose proof (ctx_sub cv env phi d gamma a a' hsub hca) as hca'.
    pose proof (leaves_gr_sub cv env phi d a a' rho hsub hga) as hga'.
    destruct (proj2 (proj2 (hif hff)) gamma rho hcf hs hgf) as [hwf [[hwPi hTPi] hmf]].
    destruct (proj2 (proj2 (hia hfa')) gamma rho hca' hs hga') as [hwa' [[hwA hTA] hma']].
    destruct (@app_slot V ST env m phi (readAt d f) (readAt d a) rho hw hn) as [X [Y [hslot [hxa hTX]]]].
    pose proof (@fn_ne_pt V ST env m phi (readAt d f) (readAt d a) rho hn) as hnf.
    change (interp cv env phi rho (readAt d f) ∈ˢ
      piV (interp cv env phi rho (readAt d A)) (fun x=>interp cv env phi (push x rho) (closeN d 1 B))) in hmf.
    pose proof (mem_piSet_of_mem_piV hmf hnf) as hslotA.
    pose proof (piSet_dom_unique hslot hslotA) as hXA; rewrite hXA in hxa.
    destruct hw as [hwf0 [hwa rest]].
    assert (hea : interp cv env phi rho (readAt d a)=interp cv env phi rho (readAt d a')).
    { apply (IsTy_eq_of_ne_pt hTA hxa hma'); intros hna hna'.
      exact (proj2 (hsem gamma rho hca hs hga hwa hna)). }
    split.
    + change (WellDenoted cv env phi rho (EApp (readAt d f) (readAt d a'))).
      cbn [WellDenoted]; split; [exact hwf0|split; [exact hwa'|]].
      rewrite <-hea; exact rest.
    + change (app (interp cv env phi rho (readAt d f)) (interp cv env phi rho (readAt d a))=
        app (interp cv env phi rho (readAt d f)) (interp cv env phi rho (readAt d a'))); rewrite hea; reflexivity.
Qed.
End Argument.
End SourceArgument.
Print Assumptions SourceArgument.reduction.
