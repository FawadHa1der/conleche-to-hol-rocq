(** Runtime universe instances of recursor constants and stored RHSs.
    Declaration-local parameter restriction is handled pointwise; no
    function-extensionality axiom or equality of source universe lists is
    introduced. Source preserving substitution is used after its actual
    declared-level guard and exact arity. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module UniverseRuleReading.
Lemma identity_cases:forall ks n,
  Level_subst_go ks(map LParam ks)n=LParam n \/
  (Level_subst_go ks(map LParam ks)n=LZero /\ forall us,Level_subst_go ks us n=LZero).
Proof.
  induction ks as[|a ks ih];intros n;[right;split;reflexivity|].
  cbn[map Level_subst_go];destruct(Name_eqb a n)eqn:he.
  - apply Name_eqb_eq in he;subst a;left;reflexivity.
  - destruct(ih n)as[hi|[hi hz]];[left;exact hi|right;split;[exact hi|]].
    intros[|u us];[reflexivity|cbn[Level_subst_go];exact(hz us)].
Qed.
Lemma restricted_identity:forall theta ks us n,
  Level_substFn(Level_substFn theta ks us)ks(map LParam ks)n=Level_substFn theta ks us n.
Proof.
  intros theta ks us n;unfold Level_substFn;destruct(identity_cases ks n)as[hi|[hi hz]];rewrite hi;
    [reflexivity|rewrite hz;reflexivity].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env).
Theorem constant:forall c ci ks theta us rho base,Env_find env c=Some ci->cv_lparams(toConstantVal ci)=ks->
  interp(em_cval m)env theta rho(EConst c us)=
  interp(em_cval m)env(Level_substFn theta ks us)base(EConst c(map LParam ks)).
Proof.
  intros c ci ks theta us rho base hc hk;cbn[interp];rewrite hc,hk.
  apply(em_cval_congr m);intro n;symmetry;apply restricted_identity.
Qed.
Theorem instantiated:forall ks us rhs,allLevelParamsDefined ks rhs=true->length us=length ks->forall theta rho,
  interp(em_cval m)env theta rho(BlockInstallation.instantiateLevels ks us rhs)=
    interp(em_cval m)env(Level_substFn theta ks us)rho rhs /\
  (WellDenoted(em_cval m)env theta rho(BlockInstallation.instantiateLevels ks us rhs)<->
    WellDenoted(em_cval m)env(Level_substFn theta ks us)rho rhs).
Proof.
  intros ks us rhs hd hl theta rho;rewrite OpenSyntaxFacts.instantiateLevels_defined by(assumption||symmetry;assumption).
  split;[apply interp_instL;exact(em_cval_congr m)|apply WellDenoted_instL;exact(em_cval_congr m)].
Qed.
End Reading.
End UniverseRuleReading.
Print Assumptions UniverseRuleReading.instantiated.
