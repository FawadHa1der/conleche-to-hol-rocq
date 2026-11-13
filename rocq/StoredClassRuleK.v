(** A stored K rule's exact raw result selects the recorded capability,
    which forces its actual class container to be singleton and nullary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor StoredLfpDatum
  StoredContainerCoverage StoredCapabilitySyntax StoredCapabilityContainer StoredRuleOrigins
  ContainerConstructorResult CheckedRuleK IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassRuleK.
Import BlockInstallation BlockPositivity BlockRecursors.
Theorem checked:forall V env ctx(datum:StoredLfpDatum.Data V),
  (forall name,ctxFind ctx name=Env_find env name)->
  StoredCapabilitySyntax.Holds env datum->StoredContainerCoverage.BlockOk env ctx datum->
  forall m former caps major,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd former caps)->
  StoredLfpDatum.member datum m=majorInd major->
  nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major)->
  forall rec rp rhss rule,In rule(tgtStoredRules(Env_find env)rec rp major rhss)->rr_k rule=true->
  exists ctor,majorCtors major=[(ctor,0)] /\rr_nfields rule=0.
Proof.
  intros V env ctx datum same capability metadata m former caps major bounded found named container rec rp rhss rule member isK.
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)
    as(j&ctor&nf&rhs&ruleAt&ctorAt&rhsAt&name&fields&params&body&kind).
  destruct(ContainerConstructorResult.checked env ctx same _ _ _ container ctor nf(nth_error_In _ _ ctorAt))
    as[cp[raw[leaf[us[lookup[strip head]]]]]].
  assert(result:getAppFn(IotaExecution.piResult(cv_type ctor))=EConst(majorInd major)us).
  { rewrite(CheckedRuleK.strip_result _ _ _ _ strip),(CheckedRuleK.result_head leaf _ _ head);exact head. }
  destruct(CheckedRuleK.capability _ _ _ _ _ _ _ _ _ _ _ _ _ member isK
    ltac:(rewrite name;exact lookup)result ltac:(rewrite <-named;exact found))as[zero flag].
  destruct(StoredCapabilityContainer.singleton V env ctx datum capability metadata m former caps bounded found flag)
    as[only[run ctorLookup]].
  rewrite named,container in run;inversion run.
  exists only;split;[assumption|rewrite fields;exact zero].
Qed.
End StoredClassRuleK.
Print Assumptions StoredClassRuleK.checked.
