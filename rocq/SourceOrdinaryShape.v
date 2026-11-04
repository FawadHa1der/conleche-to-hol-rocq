(** The syntactic data declarations and tables retained through ordinary
    definition, theorem and opaque-value extensions of the source basis. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth SourceBasisEnvironment.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOrdinaryShape.
Module BE:=SourceBasisEnvironment.
Definition dataInfo ci:=match ci with CIInd _ _|CICtor _ _ _|CIRec _ _ _ _=>true|_=>false end.
Definition OnlyBasisData env:=forall c ci,Env_find env c=Some ci ->dataInfo ci=true ->Env_find BE.env c=Some ci.
Lemma basis : OnlyBasisData BE.env.
Proof. intros c ci hf hd;exact hf. Qed.
Theorem cons : forall env ci,OnlyBasisData env ->dataInfo ci=false ->
  OnlyBasisData(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci old hn c found hf hd.
  destruct(Env_find_prepend_inv env ci found c hf)as[[he hc]|[_ hfind]].
  - subst found;rewrite hn in hd;discriminate.
  - exact(old c found hfind hd).
Qed.
Theorem recursors : forall env,OnlyBasisData env ->forall c cv mi rp rs,
  Env_find env c=Some(CIRec cv mi rp rs) ->
  c=quotIndName \/c=quotLiftName \/c=natRecName \/c=eqRecName \/c=emptyRecName \/c=falseRecName.
Proof. intros env shape c cv mi rp rs hf;exact(BE.recursors c cv mi rp rs(shape c _ hf eq_refl)). Qed.
Theorem inductives_reserved : forall env,OnlyBasisData env ->forall c cv caps,
  Env_find env c=Some(CIInd cv caps) ->Name_mem c reservedBasisNames=true.
Proof. intros env shape c cv caps hf;exact(BE.all_reserved c _(shape c _ hf eq_refl)). Qed.
Section Tables.
Context {V : Type} `{ST:SetTheory V}.
Theorem growth_tables : forall env(cv:Name->(Name->nat)->V)env'(cv':Name->(Name->nat)->V),
  EnvironmentGrowth.Grows env cv env' cv' ->env_tables env'=env_tables env.
Proof. intros env cv env' cv' h;induction h;[reflexivity|exact IHh]. Qed.
End Tables.
End SourceOrdinaryShape.
Print Assumptions SourceOrdinaryShape.recursors.
