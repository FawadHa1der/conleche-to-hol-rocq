(** Convert the executed iota certificate spine to the original constructor
    telescope. The stored raw arity is used explicitly, including Prop slots. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceReduction SourceClaims SourceIotaCertificates
  IotaExecution TelescopeSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIotaTeleFit.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma arity_close : forall n T d k, SpineModel.teleArity n T=true -> SpineModel.teleArity n (closeN d k T)=true.
Proof.
  induction n as [|n ih]; intros T d k h; [reflexivity|].
  destruct T; try discriminate; cbn [closeN SpineModel.teleArity]; apply ih; exact h.
Qed.
Lemma arity_instantiate : forall n T a k, SpineModel.teleArity n T=true -> SpineModel.teleArity n (instantiate1 T a k)=true.
Proof.
  induction n as [|n ih]; intros T a k h; [reflexivity|].
  destruct T; try discriminate; cbn [instantiate1 SpineModel.teleArity]; apply ih; exact h.
Qed.
Section Fits.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat) (d : nat) (rho : nat->V).
Let cv := em_cval m.
Theorem original : forall T args,
  SourceIotaCertificates.Fit env m phi d rho T args ->
  Frame d T -> Forall (Frame d) args -> SpineModel.teleArity (length args) T=true ->
  exists rest, SpineModel.TeleFit cv env phi rho (readAt d T) (map (fun a=>interp cv env phi rho (readAt d a)) args) rest.
Proof.
  intros T args h; induction h as [T|A B a args hwa hma hrest ih]; intros hf hframes ha.
  - eexists; constructor.
  - inversion hframes as [|? ? hfa hfas]; subst.
    destruct (proj1 (SourceReduction.frame_pi d A B) hf) as [hfA [hwB [hbB hlB]]].
    cbn [length SpineModel.teleArity] in ha.
    destruct (ih (frame_instantiate d B a hwB hbB hlB hfa) hfas (arity_instantiate (length args) B a 0 ha)) as [rest hfit].
    assert (hout : readAt d (instantiate1 B a 0)=inst0 (closeN d 1 B) (readAt d a)).
    { unfold readAt,inst0; apply closeN_instantiate1; [apply wscoped_range; exact hwB|exact hbB|exact (proj1 (proj2 hfa))]. }
    rewrite hout in hfit; exists rest; change (SpineModel.TeleFit cv env phi rho (EForall (readAt d A) (closeN d 1 B))
      (interp cv env phi rho (readAt d a)::map (fun a=>interp cv env phi rho (readAt d a)) args) rest).
    constructor; [exact hma|].
    apply (proj1 (TelescopeSubstitution.fit_inst0 cv env phi _ (closeN d 1 B) (readAt d a) rho rest
      ltac:(rewrite length_map; apply arity_close; exact ha))); exact hfit.
Qed.
Variable (gamma : list Expr) (ops : CheckerOps).
Hypothesis infer_calls : forall e T, opInfer ops env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls : forall a b, opDefEq ops env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis sat : Sat cv env phi gamma rho.
Theorem run : forall T args,
  IotaExecution.iotaCertsFull ops env d T args=ret true ->
  SourceIotaCertificates.Good env m phi d gamma rho T ->
  Forall (SourceIotaCertificates.Good env m phi d gamma rho) args ->
  WellDenoted cv env phi rho (readAt d T) -> SpineModel.teleArity (length args) T=true ->
  exists rest, SpineModel.TeleFit cv env phi rho (readAt d T) (map (fun a=>interp cv env phi rho (readAt d a)) args) rest.
Proof.
  intros T args h hg hgs hw ha.
  apply original; [exact (SourceIotaCertificates.run env m phi d gamma rho ops infer_calls defeq_calls sat T args h hg hgs hw)|exact (proj1 hg)| |exact ha].
  eapply Forall_impl; [|exact hgs]; intros a hgood; exact (proj1 hgood).
Qed.
End Fits.
End SourceIotaTeleFit.
Print Assumptions SourceIotaTeleFit.run.
