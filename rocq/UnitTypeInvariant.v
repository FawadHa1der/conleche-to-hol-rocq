(** Unitlike value invariants initialize on the actual basis-backed source
    environments and survive declarations that add no new inductive former.
    Transport quantifies over semantic arguments, so it does not require
    reproducing new argument values by old syntax. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  SourceOrdinaryShape SourceUnitCertificate SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module UnitTypeInvariant.
Definition NotFormer ci:=match ci with CIInd _ _=>False|_=>True end.
Section Invariant.
Context{V:Type}{ST:SetTheory V}.
Theorem reserved:forall env(cval:Name->(Name->nat)->V),
  (forall name cv caps,Env_find env name=Some(CIInd cv caps)->Name_mem name reservedBasisNames=true)->
  SourceUnitCertificate.UnitTypes env cval.
Proof. intros env cval hr name cv caps hc hu hn;rewrite(hr name cv caps hc)in hn;discriminate. Qed.
Theorem basis_backed:forall env(cval:Name->(Name->nat)->V),SourceOrdinaryShape.OnlyBasisData env->
  SourceUnitCertificate.UnitTypes env cval.
Proof. intros env cval hs;apply reserved;exact(SourceOrdinaryShape.inductives_reserved env hs). Qed.
Theorem empty:forall cval:Name->(Name->nat)->V,SourceUnitCertificate.UnitTypes Env_empty cval.
Proof. intros cval;apply reserved;intros;discriminate. Qed.
Theorem transfer:forall env cval env' cval',
  (forall n cv caps,Env_find env' n=Some(CIInd cv caps)->
    Env_find env n=Some(CIInd cv caps) /\forall phi,cval' n phi=cval n phi)->
  SourceUnitCertificate.UnitTypes env cval->SourceUnitCertificate.UnitTypes env' cval'.
Proof.
  intros env cval env' cval' hback hs n cv caps hf hu hn phi args hl ht x y hx hy.
  destruct(hback n cv caps hf)as[hc hv];rewrite hv in ht,hx,hy;exact(hs n cv caps hc hu hn phi args hl ht x y hx hy).
Qed.
Theorem grows:forall env cval env' cval',EnvironmentGrowth.Grows env cval env' cval'->
  (forall n cv caps,Env_find env' n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps))->
  SourceUnitCertificate.UnitTypes env cval->SourceUnitCertificate.UnitTypes env' cval'.
Proof.
  intros env cval env' cval' hg hb hs;apply(transfer env cval env' cval');[|exact hs].
  intros n cv caps hf;pose proof(hb n cv caps hf)as hc;split;[exact hc|exact(proj2(EnvironmentGrowth.grows_find_value hg n hc))].
Qed.
Theorem cons:forall env cval ci value,NotFormer ci->SourceUnitCertificate.UnitTypes env cval->
  SourceUnitCertificate.UnitTypes(mkEnv(ci::env_consts env)(env_tables env))(extend_cval cval(ci_name ci)value).
Proof.
  intros env cval ci value hn hs;apply(transfer env cval _ _);[|exact hs].
  intros n cv caps hf;destruct(Env_find_prepend_inv env ci(CIInd cv caps)n hf)as[[he hc]|[hne hold]].
  - subst ci;contradiction.
  - split;[exact hold|intro phi;unfold extend_cval;rewrite hne;reflexivity].
Qed.
Theorem tables:forall env cval tables,SourceUnitCertificate.UnitTypes env cval->
  SourceUnitCertificate.UnitTypes(mkEnv(env_consts env)tables)cval.
Proof. intros env cval tables hs;apply(transfer env cval _ _);[intros;split;[assumption|reflexivity]|exact hs]. Qed.
End Invariant.
End UnitTypeInvariant.
Print Assumptions UnitTypeInvariant.basis_backed.
Print Assumptions UnitTypeInvariant.cons.
