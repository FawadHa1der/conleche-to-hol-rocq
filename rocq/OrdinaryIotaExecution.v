(** The actual source iota loop uses a named persistent instance. This
    theorem is independent of declaration history, so the same derived
    installed laws apply after later fresh model extensions. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall IotaExecution IotaRunFacts
  SourceClaims SourceReduction NonpointRuleSource NonpointMajor OrdinaryIotaInstance.
Import ListNotations.
Unset Implicit Arguments.
Module OrdinaryIotaExecution.
Import BlockInstallation.
Lemma last_split:forall(A:Type)(xs:list A)n z,length xs=n+1->xs=firstn n xs++[nth n xs z].
Proof. intros A xs;induction xs as[|a xs ih];intros[|n]z h;cbn in *;try discriminate.
  - destruct xs;[reflexivity|discriminate].
  - f_equal;apply ih;lia.
Qed.
Section Execution.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(base:nat->V)(theta:Name->nat)(rcv:ConstantVal)(us:list Level)
  (mi rp:nat)(rules:list RecRule).
Hypothesis instance:OrdinaryIotaInstance.Holds(em_cval model)env base theta rcv us mi rp rules.
Definition preparedCall args major:=mkAppN(EConst(cv_name rcv)us)(firstn mi args++[major]).
Theorem prepared:forall mode runops d args major reduct,length args=mi+1->
  IotaExecution.iotaPrepared mode runops env d rcv mi rp rules us args major=ret(Some reduct)->
  SourceClaims.Red env model theta d(preparedCall args major)reduct.
Proof.
  intros mode runops d args major reduct hlen hrun.
  destruct(IotaRunFacts.prepared_success _ _ _ _ _ _ _ _ _ _ _ _ hrun)
    as[name[ctorUs[cv[cnP[cnF[rule[hhead[hfind[hselected[hcargs[hfire hred]]]]]]]]]]].
  assert(hmajor:mkAppN(EConst name ctorUs)(getAppArgs major)=major)by(rewrite <-hhead;apply mkAppN_getApp).
  assert(hrlen:length(firstn mi args)=mi)by(rewrite length_firstn,hlen;lia).
  assert(hprefix:firstn rp(firstn mi args)=firstn rp args).
  { rewrite firstn_firstn;replace(Nat.min rp mi)with rp by(pose proof(OrdinaryIotaInstance.prefix_le _ _ _ _ _ _ _ _ _ instance);lia);reflexivity. }
  pose proof(OrdinaryIotaInstance.selected env model base theta rcv us mi rp rules instance name ctorUs rule d
    (firstn mi args)(getAppArgs major)hselected hrlen hcargs)as hclaim.
  unfold NonpointRuleSource.call,NonpointRuleSource.reduct in hclaim;rewrite hmajor,hprefix in hclaim;rewrite hred;exact hclaim.
Qed.
Theorem reduction:forall mode runops prepare d e reduct,
  getAppFn e=EConst(cv_name rcv)us->
  (forall a b,prepare env d(cv_name rcv)rules a=ret b->SourceClaims.Red env model theta d a b)->
  IotaExecution.iotaRec mode runops prepare env d e=ret(Some reduct)->SourceClaims.Red env model theta d e reduct.
Proof.
  intros mode runops prepare d e reduct hhead hprepare hrun.
  destruct(IotaRunFacts.iota_success _ _ _ _ _ _ _ hrun)
    as[name[us'[cv[mi'[rp'[rules'[major[hh[hlookup[hlen[hus[htype[hp hf]]]]]]]]]]]]].
  rewrite hhead in hh;inversion hh;subst name us'.
  rewrite(OrdinaryIotaInstance.rec_lookup _ _ _ _ _ _ _ _ _ instance)in hlookup;
    inversion hlookup;subst cv mi' rp' rules'.
  assert(eshape:e=mkAppN(EConst(cv_name rcv)us)(firstn mi(getAppArgs e)++[nth mi(getAppArgs e)(EBVar 0)])).
  { rewrite <-(last_split Expr(getAppArgs e)mi(EBVar 0)hlen),<-hhead;symmetry;apply mkAppN_getApp. }
  assert(hstep:SourceClaims.Red env model theta d e(preparedCall(getAppArgs e)major)).
  { unfold preparedCall;rewrite eshape at 1.
    eapply(NonpointMajor.preparation env model theta base)with(mi:=mi).
    - exact(OrdinaryIotaInstance.major_law _ _ _ _ _ _ _ _ _ instance).
    - rewrite length_firstn,hlen;lia.
    - apply hprepare;exact hp. }
  eapply(SourceReduction.trans env model theta d);[exact hstep|exact(prepared mode runops d _ _ _ hlen hf)].
Qed.
End Execution.
End OrdinaryIotaExecution.
Print Assumptions OrdinaryIotaExecution.reduction.
