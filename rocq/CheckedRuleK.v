(** A stored K rule selects the capability of its actually checked
    constructor's result member. This joins rule generation, raw constructor
    return validation and installed former metadata; it does not identify
    member names or constructor shapes by an unchecked convention. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity
  BlockRecursor CtorCheckFacts IotaExecution StoredKLinks.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedRuleK.
Import BlockInstallation BlockPositivity BlockRecursors.
Module B:=InductiveBlocks.
Lemma strip_result:forall n T ds body,B.stripPis n T=Some(ds,body)->
  IotaExecution.piResult T=IotaExecution.piResult body.
Proof.
  induction n;intros T ds body hs;cbn[B.stripPis]in hs.
  - inversion hs;reflexivity.
  - destruct T;try discriminate;destruct(B.stripPis n T2)as[[more tail]|]eqn:ht;try discriminate.
    inversion hs;subst;exact(IHn T2 more body ht).
Qed.
Lemma result_head:forall e name us,getAppFn e=EConst name us->IotaExecution.piResult e=e.
Proof. intros e name us he;destruct e;try discriminate;reflexivity. Qed.
Theorem constructor_head:forall ops env0 env name lps np ni s prop large cv nf former out sorts,
  checkSumCtor ops env0 env name lps np ni s prop large cv nf former=ret(out,sorts)->
  getAppFn(IotaExecution.piResult(cv_type cv))=EConst name(map LParam lps).
Proof.
  intros ops env0 env name lps np ni s prop large cv nf former out sorts hr.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)
    as[he[hchecked[bs[body[pfvs[ptail[tfvs[ttail[fvs[rest[hs[hh more]]]]]]]]]]]].
  rewrite(strip_result _ _ _ _ hs),(result_head body name(map LParam lps)hh);exact hh.
Qed.
Theorem capability:forall find rec rp major rhss rule ctor cnP nf target levels former cap,
  In rule(tgtStoredRules find rec rp major rhss)->rr_k rule=true->
  find(rr_ctor rule)=Some(CICtor ctor cnP nf)->
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst target levels->
  find target=Some(CIInd former cap)->nf=0 /\caps_ruleK cap=true.
Proof.
  intros find rec rp major rhss rule ctor cnP nf target levels former cap hr hk hc hh hf.
  destruct(StoredKLinks.checked _ _ _ _ _ _ hr hk)as[ctor'[np'[target'[levels'[former'[cap'[hc'[hh'[hf' hk']]]]]]]]].
  rewrite hc in hc';inversion hc';subst ctor' np' nf.
  rewrite hh in hh';inversion hh';subst target' levels'.
  rewrite hf in hf';inversion hf';subst former' cap';split;[reflexivity|exact hk'].
Qed.
Theorem accepted:forall ops env0 env name lps np ni s prop large ctor nf former out sorts
  find rec rp major rhss rule cap,
  checkSumCtor ops env0 env name lps np ni s prop large ctor nf former=ret(out,sorts)->
  In rule(tgtStoredRules find rec rp major rhss)->rr_k rule=true->
  find(rr_ctor rule)=Some(CICtor ctor np nf)->find name=Some(CIInd former cap)->
  nf=0 /\caps_ruleK cap=true.
Proof.
  intros ops env0 env name lps np ni s prop large ctor nf former out sorts find rec rp major rhss rule cap
    hc hr hk hctor hformer.
  exact(capability find rec rp major rhss rule ctor np nf name(map LParam lps)former cap hr hk hctor
    (constructor_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)hformer).
Qed.
End CheckedRuleK.
Print Assumptions CheckedRuleK.accepted.
