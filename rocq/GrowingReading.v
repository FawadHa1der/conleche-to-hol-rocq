(** Repeated fresh assignments preserve both typed readings and the
    arbitrary-frame readings used to construct inductive families. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  EnvironmentGrowth ResolvedReading.
Unset Implicit Arguments.
Module GrowingReading.
Section Growth.
Context{V:Type}{ST:SetTheory V}.
Theorem lookup:forall env(cval:Name->(Name->nat)->V)env'(cval':Name->(Name->nat)->V),EnvironmentGrowth.Grows env cval env' cval'->
  ResolvedReading.LookupExt env env'.
Proof. intros env cval env' cval' hg c ci hc;exact(proj1(EnvironmentGrowth.grows_find_value hg c hc)). Qed.
Theorem values:forall env(cval:Name->(Name->nat)->V)env'(cval':Name->(Name->nat)->V),EnvironmentGrowth.Grows env cval env' cval'->
  ResolvedReading.ValuesExt cval cval' env.
Proof.
  intros env cval env' cval' hg c hc phi;destruct(ResolvedReading.resolved_find env c hc)as[ci hi].
  exact(proj2(EnvironmentGrowth.grows_find_value hg c hi)phi).
Qed.
Theorem resolved:forall env(cval:Name->(Name->nat)->V)env'(cval':Name->(Name->nat)->V),EnvironmentGrowth.Grows env cval env' cval'->
  forall e,BlockInstallation.constsResolve env e=true->forall phi rho,
  interp cval' env' phi rho e=interp cval env phi rho e.
Proof. intros env cval env' cval' hg;apply ResolvedReading.interp_resolved;[exact(lookup env cval env' cval' hg)|exact(values env cval env' cval' hg)]. Qed.
Theorem typed:forall env(cval:Name->(Name->nat)->V)env'(cval':Name->(Name->nat)->V),EnvironmentGrowth.Grows env cval env' cval'->
  forall phi e rho,WellDenoted cval env phi rho e->
  interp cval' env' phi rho e=interp cval env phi rho e /\ WellDenoted cval' env' phi rho e.
Proof.
  intros env cval env' cval' hg;induction hg;intros phi e rho hw;[auto|].
  destruct(IHhg phi e rho hw)as[he hw'];
    destruct(interp_WellDenoted_extend cval env ci value phi e rho H hw')as[he' hw''];split;[transitivity(interp cval env phi rho e);assumption|exact hw''].
Qed.
End Growth.
End GrowingReading.
Print Assumptions GrowingReading.typed.
