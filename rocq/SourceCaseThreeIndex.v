(** The executed case-three gate identifies its constructor residual with
    the recursor's expected former application. Source constructor checks
    determine the result head, parameter prefix and index arity; runtime
    level/parameter/index checks supply the actual semantic comparisons. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts SourceClaims SourceConstructorResidual SourceIotaIndexReading
  IotaExecution IotaRunFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCaseThreeIndex.
Import BlockInstallation BlockPositivity OpenSyntaxFacts.
Lemma residual:forall ops env d T args,IotaExecution.CertifiedSpine ops env d T args->
  exists result,IotaExecution.piResidual T args=Some result.
Proof.
  intros ops env d T args h;induction h as[T|A B a args ta hi he htail ih].
  - exists T;reflexivity.
  - exact ih.
Qed.
Section Gate.
Context{V:Type}{ST:SetTheory V}.
Variables(next:Env)(model:EnvModel next)(phi:Name->nat)(calls:CheckerOps).
Hypothesis equal:forall d a b,opDefEq calls next d a b=ret true->SourceClaims.DefEq next model phi d a b.
Theorem result:forall declCalls env0 env name lps np ni sort prop large ctor nf former out sorts,
  checkSumCtor declCalls env0 env name lps np ni sort prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=lps->forall mode d recval mi rp rule us ctorUs args margs,
  verifiedChecks mode=true->rr_ctorParams rule=np->mi-rp=ni->mi<=length args->
  length ctorUs=length lps->length margs=np+nf->Forall(fun a=>bvarBound a=0)margs->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode calls next d recval mi rp rule ctor us ctorUs args margs=ret true->
  exists body,IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some body /\
    SourceClaims.DefEq next model phi d body
      (mkAppN(EConst name(fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp)))
        (snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp)++skipn rp(firstn mi args))).
Proof.
  intros declCalls env0 env name lps np ni sort prop large ctor nf former out sorts hc hlevels
    mode d recval mi rp rule us ctorUs args margs hm hnp hni hargs hus hlen hbound hcase hfire.
  destruct(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hfire hm hcase)as[hu[hp[hcert hidx]]].
  destruct(residual calls next d _ margs(IotaExecution.iotaCertsFull_success _ _ _ _ _ hcert))as[body hbody].
  destruct(SourceConstructorResidual.result declCalls env0 env name lps np ni sort prop large ctor nf former out sorts
    hc hlevels ctorUs margs body hus hlen hbound hbody)as[hhead[hlenargs[hparams hindices]]].
  exists body;split;[exact hbody|].
  apply(SourceIotaIndexReading.result next model phi calls equal d mi rp np _ margs
    (skipn rp(firstn mi args))body name ctorUs
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))
    (snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))hbody hhead hu).
  - rewrite hparams;rewrite hnp in hp;exact hp.
  - rewrite length_skipn,length_firstn,Nat.min_l by exact hargs;reflexivity.
  - rewrite hindices;exact(eq_sym hni).
  - rewrite hnp in hidx;exact hidx.
Qed.
End Gate.
End SourceCaseThreeIndex.
Print Assumptions SourceCaseThreeIndex.result.
