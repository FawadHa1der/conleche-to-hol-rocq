(** Original raw field typing and fitted payloads survive the actual
    semantic environment extension, including newly installed tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics HoleMono
  SourceModelExtension SourceRawTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRawTelescopeGrowth.
Module HM:=HoleMonotonicity.
Module R:=SourceRawTelescope.
Section Growth.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V)
  (extension:SourceModelExtension.Holds env cval next nextval)(phi:Name->nat).
Theorem good:forall fs rho,R.Good cval env phi fs rho->R.Good nextval next phi fs rho.
Proof.
  induction fs;intros rho hg;[exact I|].
  destruct hg as[hw[ht hg]];destruct(SourceModelExtension.denotation env cval next nextval extension a phi rho hw)as[he hn].
  cbn[R.Good];rewrite he;split;[exact hn|split;[exact ht|intros x hx;apply IHfs;exact(hg x hx)]].
Qed.
Theorem fit:forall fs rho,R.Good cval env phi fs rho->forall xs,
  HM.SpineFit cval env phi rho fs xs->HM.SpineFit nextval next phi rho fs xs.
Proof.
  induction fs;intros rho hg[|x xs]hf;cbn[HM.SpineFit]in hf|-*;try exact hf.
  destruct hg as[hw[ht hg]];destruct hf as[hx hxs].
  rewrite(proj1(SourceModelExtension.denotation env cval next nextval extension a phi rho hw)).
  split;[exact hx|apply IHfs;[exact(hg x hx)|exact hxs]].
Qed.
End Growth.
End SourceRawTelescopeGrowth.
Print Assumptions SourceRawTelescopeGrowth.fit.
