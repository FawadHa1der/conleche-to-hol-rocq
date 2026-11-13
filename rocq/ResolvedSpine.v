(** Raw supported telescope fits are unchanged by semantic environment
    extension, in either direction and at arbitrary argument frames. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall HoleMono ResolvedReading SourceModelExtension.
Unset Implicit Arguments.
Module ResolvedSpine.
Import BlockInstallation.
Section Growth.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V)
  (extension:SourceModelExtension.Holds env cval next nextval).
Theorem fits:forall fields,Forall(fun e=>constsResolve env e=true)fields->forall phi rho xs,
  HoleMonotonicity.SpineFit nextval next phi rho fields xs<->HoleMonotonicity.SpineFit cval env phi rho fields xs.
Proof.
  intros fields supported;induction supported;intros phi rho[|x' xs];try reflexivity.
  cbn[HoleMonotonicity.SpineFit].
  rewrite(ResolvedReading.interp_resolved cval nextval env next
    (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)x H phi rho).
  rewrite IHsupported;reflexivity.
Qed.
Theorem values:forall fields,Forall(fun e=>constsResolve env e=true)fields->forall phi rho,
  map(interp nextval next phi rho)fields=map(interp cval env phi rho)fields.
Proof.
  intros fields supported phi rho;apply map_ext_in;intros a inside.
  exact(ResolvedReading.interp_resolved cval nextval env next
    (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)a
    (proj1(Forall_forall _ _)supported a inside)phi rho).
Qed.
End Growth.
End ResolvedSpine.
Print Assumptions ResolvedSpine.fits.
