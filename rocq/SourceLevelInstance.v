(** An actual constant universe instance is its identity instance at the
    preserving source substitution. Complete arity is required, exactly
    as checked at constant/projection use; duplicate names need no extra
    assumption because both lookups select their first occurrence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare SourceLevelSupport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLevelInstance.
Lemma identity_member:forall ps phi n,In n ps->Level_substFn phi ps(map LParam ps)n=phi n.
Proof.
  induction ps as[|p ps ih];intros phi n hin;[contradiction|].
  unfold Level_substFn;cbn[map Level_subst_go];destruct(Name_eqb p n)eqn:he.
  - apply Name_eqb_eq in he;subst p;reflexivity.
  - apply ih;destruct hin as[heq|hin];[subst p;rewrite Name_eqb_refl in he;discriminate|exact hin].
Qed.
Lemma absent:forall ps us phi n,~In n ps->Level_substFn phi ps us n=0.
Proof.
  induction ps as[|p ps ih];intros[|u us]phi n hn;unfold Level_substFn;cbn[Level_subst_go];try reflexivity.
  destruct(Name_eqb p n)eqn:he.
  - apply Name_eqb_eq in he;subst p;exfalso;apply hn;left;reflexivity.
  - apply ih;intro hi;apply hn;right;exact hi.
Qed.
Theorem restricted:forall ps us phi,length us=length ps->forall n,
  Level_substFn phi ps us n=Level_substFn(UniverseCompare.substFn phi ps us)ps(map LParam ps)n.
Proof.
  intros ps us phi hlen n;destruct(in_dec Name_eq_dec n ps)as[hin|hout].
  - rewrite identity_member by exact hin;symmetry;apply SourceLevelSupport.substitutions_agree;[symmetry;exact hlen|exact hin].
  - rewrite !absent by exact hout;reflexivity.
Qed.
Section Constant.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env).
Hypothesis congruent:forall c phi psi,(forall n,phi n=psi n)->cval c phi=cval c psi.
Theorem constant:forall name ci,Env_find env name=Some ci->forall ps,cv_lparams(toConstantVal ci)=ps->
  forall us phi rho,length us=length ps->
  interp cval env phi rho(EConst name us)=
  interp cval env(UniverseCompare.substFn phi ps us)rho(EConst name(map LParam ps)).
Proof.
  intros name ci hc ps hp us phi rho hlen;cbn[interp];rewrite hc,hp;apply congruent;apply restricted;exact hlen.
Qed.
End Constant.
End SourceLevelInstance.
Print Assumptions SourceLevelInstance.constant.
