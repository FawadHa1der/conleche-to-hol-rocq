(** Projection congruence uses the primitive proof-point law. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims.
Unset Implicit Arguments.
Module SourceProjection.
Import BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext.
Section Congruence.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv:=em_cval m.
Theorem reduction : forall d sn i e e', SourceClaims.Red env m phi d e e' ->
  SourceClaims.Red env m phi d (EProj sn i e) (EProj sn i e').
Proof.
  intros d sn i e e' hr hf; change (Frame d e) in hf.
  destruct (hr hf) as [hf' [hsub hsem]]; split; [exact hf'|split; [exact hsub|]].
  intros gamma rho hc hs hg [hex hw] hn.
  assert (hne : interp cv env phi rho (readAt d e)<>pt).
  { intro he; apply hn; change (field (S i) (interp cv env phi rho (readAt d e))=pt); rewrite he; apply field_pt. }
  destruct (hsem gamma rho hc hs hg hw hne) as [hw' he].
  split; [split; assumption|change (field (S i) (interp cv env phi rho (readAt d e))=
    field (S i) (interp cv env phi rho (readAt d e'))); fold cv in he; rewrite he; reflexivity].
Qed.
Theorem equality : forall d sn sn' i e e', SourceClaims.DefEq env m phi d e e' ->
  SourceClaims.DefEq env m phi d (EProj sn i e) (EProj sn' i e').
Proof.
  intros d sn sn' i e e' he gamma rho hf hf' hc hc' hs hg hg' [_ hw] [_ hw'] hn hn'.
  assert (hne : interp cv env phi rho (readAt d e)<>pt).
  { intro h; apply hn; change (field (S i) (interp cv env phi rho (readAt d e))=pt); rewrite h; apply field_pt. }
  assert (hne' : interp cv env phi rho (readAt d e')<>pt).
  { intro h; apply hn'; change (field (S i) (interp cv env phi rho (readAt d e'))=pt); rewrite h; apply field_pt. }
  pose proof (he gamma rho hf hf' hc hc' hs hg hg' hw hw' hne hne') as h.
  change (field (S i) (interp cv env phi rho (readAt d e))=field (S i) (interp cv env phi rho (readAt d e'))).
  fold cv in h; rewrite h; reflexivity.
Qed.
End Congruence.
End SourceProjection.
Print Assumptions SourceProjection.reduction.
