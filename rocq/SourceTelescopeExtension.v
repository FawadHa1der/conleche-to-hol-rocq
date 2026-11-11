(** Fitted raw constructor arguments give graded slots in the final model.
    The old checked telescope transfers through genuine semantic extension,
    and the head type is the model's actual stored universe instance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall
  HoleMono SpineModel SourceModelExtension SourceProjectionTypes SourcePreservingLevels OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTelescopeExtension.
Import BlockInstallation OpenSyntaxFacts.
Section Telescope.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem prefix:forall n T ds body,InductiveBlocks.stripPis n T=Some(ds,body)->forall rho ps xs rest,
  HoleMonotonicity.SpineFit cval env phi rho ds ps->
  SpineModel.TeleFit cval env phi(HoleMonotonicity.consList ps rho)body xs rest->
  SpineModel.TeleFit cval env phi rho T(ps++xs)rest.
Proof.
  induction n as[|n ih];intros T ds body hs rho ps xs rest hp hf.
  - cbn[InductiveBlocks.stripPis]in hs;inversion hs;subst ds body;destruct ps;[exact hf|contradiction].
  - destruct T;try discriminate;cbn[InductiveBlocks.stripPis]in hs.
    destruct(InductiveBlocks.stripPis n T2)as[[more tail]|]eqn:ht;try discriminate;inversion hs;subst ds tail.
    destruct ps as[|p ps];[contradiction|];destruct hp as[hp hps];cbn[app];constructor;[exact hp|].
    exact(ih T2 more body ht(push p rho)ps xs rest hps hf).
Qed.
End Telescope.
Section Transfer.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V)
  (extension:SourceModelExtension.Holds env cval next nextval)(phi:Name->nat).
Theorem fitted:forall xs rho T rest,SpineModel.TeleFit cval env phi rho T xs rest->
  WellDenoted cval env phi rho T->SpineModel.TeleFit nextval next phi rho T xs rest.
Proof.
  intros xs rho T rest hf;induction hf as[rho T|rho A B a xs rest ha hb ih];intro hw.
  - rewrite <-(proj1(SourceModelExtension.denotation _ _ _ _ extension T phi rho hw));constructor.
  - cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
    constructor.
    + rewrite(proj1(SourceModelExtension.denotation _ _ _ _ extension A phi rho hwA));exact ha.
    + exact(ih(hwB a ha)).
Qed.
End Transfer.
Section Slots.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(model:EnvModel next)
  (extension:SourceModelExtension.Holds env cval next(em_cval model)).
Theorem instance:forall name ci,Env_find next name=Some ci->
  allLevelParamsDefined(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci))=true->
  forall phi us rho xs rest,length us=length(cv_lparams(toConstantVal ci))->
  let psi:=UniverseCompare.substFn phi(cv_lparams(toConstantVal ci))us in
  WellDenoted cval env psi rho(cv_type(toConstantVal ci))->
  SpineModel.TeleFit cval env psi rho(cv_type(toConstantVal ci))xs rest->
  SpineModel.Slots(SourceProjectionTypes.head(em_cval model)next phi name us)xs.
Proof.
  intros name ci hc hd phi us rho xs rest hu psi hw hf.
  destruct(@em_type_ok V ST next model name ci hc phi rho us hu)as[hwNew[ht hm]].
  rewrite <-(instantiateLevels_defined _ _ _ (eq_sym hu)hd)in hwNew,hm.
  rewrite(SourcePreservingLevels.denotation _ _ (em_cval_congr model))in hwNew.
  rewrite(SourcePreservingLevels.value _ _ (em_cval_congr model))in hm.
  rewrite SourceProjectionTypes.head_rho in hm.
  exact(proj1(@SpineModel.slots_of_fit V ST(em_cval model)next psi xs rho _ rest _
    (fitted env cval next(em_cval model)extension psi xs rho _ rest hf hw)hwNew hm)).
Qed.
End Slots.
End SourceTelescopeExtension.
Print Assumptions SourceTelescopeExtension.instance.
