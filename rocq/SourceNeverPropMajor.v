(** The actual no-certificate branch is either the K shortcut or a
    positive payload universe. This uses stored zeroness metadata and
    the exact source preserving universe substitution, including runtime
    universe arguments. It does not assume a nonpoint major globally. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax LevelCompare BlockParts IotaExecution IotaPropWhen.
Unset Implicit Arguments.
Module SourceNeverPropMajor.
Theorem positive:forall env rule ctor T levels former caps sort us phi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->
  Env_find env T=Some(CIInd former caps)->caps_sortZ caps=InductiveBlocks.zeronessOf sort->
  rr_k rule=false->IotaExecution.iotaCase3 env rule ctor us=false->
  Level_eval(UniverseCompare.substFn phi(cv_lparams former)us)sort<>0.
Proof.
  intros env rule ctor T levels former caps sort us phi hh hf hc hk hr.
  unfold IotaExecution.iotaCase3,IotaExecution.iotaCtorNeverProp in hr;rewrite hk,hh,hf in hr.
  cbn[negb andb]in hr;apply negb_false_iff in hr;apply andb_true_iff in hr as[hu hn].
  exact(IotaPropWhen.never_nonzero caps sort(cv_lparams former)us phi hc hn).
Qed.
Theorem classified:forall env rule ctor T levels former caps sort us phi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->
  Env_find env T=Some(CIInd former caps)->caps_sortZ caps=InductiveBlocks.zeronessOf sort->
  IotaExecution.iotaCase3 env rule ctor us=false->
  rr_k rule=true \/Level_eval(UniverseCompare.substFn phi(cv_lparams former)us)sort<>0.
Proof.
  intros env rule ctor T levels former caps sort us phi hh hf hc hr.
  destruct(rr_k rule)eqn:hk;[left;reflexivity|right].
  exact(positive env rule ctor T levels former caps sort us phi hh hf hc hk hr).
Qed.
End SourceNeverPropMajor.
Print Assumptions SourceNeverPropMajor.classified.
