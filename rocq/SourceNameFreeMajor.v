(** K, eta and conjunction rescue fabricate only stored constructor
    heads. The eta-head condition is local to an actually selected rule;
    projection tags themselves do not contribute to occDeep. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax MemberNameSyntax BlockInstall IotaExecution MajorPreparation CoreReduction
  CachedMajorTypes CachedMajorBranches CachedMajorConversion SourceNameFreeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNameFreeMajor.
Import BlockInstallation SourceNameFreeSyntax CachedMajorBranches IotaExecution.
Definition Heads env names rules:=forall rl,In rl rules->rr_eta rl=true->forall cvj np nf T us cvT caps,
  Env_find env(rr_ctor rl)=Some(CICtor cvj np nf)->
  getAppFn(IotaExecution.piResult(cv_type cvj))=EConst T us->
  Env_find env T=Some(CIInd cvT caps)->Name_mem(caps_etaCtor caps)names=false.
Definition Installed env names:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->
  Name_mem c names=false->Heads env names rules.
Lemma fabrication:forall names mode r env d tm major fab v,R names major->R names fab->
  MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tm major fab=ret v->R names v.
Proof.
  intros names mode r env d tm major fab v hm hf hr;unfold MajorPreparation.checkedFabrication in hr.
  destruct(MajorPreparation.scopeAllowed d fab major);[|inversion hr;subst;exact hm].
  apply bind_ok in hr as[tf[ht hr]];apply bind_ok in hr as[eq[he hr]];destruct eq;[|inversion hr;subst;exact hm].
  apply bind_ok in hr as[ok[ho hr]];destruct ok;inversion hr;subst;assumption.
Qed.
Lemma eta_args:forall names T xs major nf,Forall(R names)xs->R names major->
  Forall(R names)(MajorPreparation.etaFabArgs T xs major nf).
Proof.
  intros names T xs major nf hx hm;unfold MajorPreparation.etaFabArgs;apply Forall_app;split;[exact hx|].
  unfold MajorPreparation.etaProjs;apply Forall_forall;intros x hi;apply in_map_iff in hi as[j[<- hj]];exact hm.
Qed.
Lemma branch:forall names mode r env d branch rl cvj np T cvT caps major tm v,
  Name_mem(rr_ctor rl)names=false->(branch=Eta->Name_mem(caps_etaCtor caps)names=false)->R names major->R names tm->
  after mode r env d branch rl cvj np T cvT caps major tm=ret v->R names v.
Proof.
  intros names mode r env d branch rl cvj np T cvT caps major tm v hc heta hm ht hr;
    unfold after in hr;destruct(getAppFn tm);try solve[inversion hr;subst;exact hm].
  destruct branch.
  - destruct(Name_eqb n T&&(length(cv_lparams cvj)=?length l));[|inversion hr;subst;exact hm].
    destruct(np<=?length(getAppArgs tm));[|inversion hr;subst;exact hm].
    eapply fabrication;[exact hm| |exact hr];apply apps;[exact hc|apply first,args;exact ht].
  - destruct(Name_eqb n T&&(length(getAppArgs tm)=?caps_etaParams caps)&&
      (length l=?length(cv_lparams cvT))&&capsNeverZero(cv_lparams cvT)l caps&&
      negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
      MajorPreparation.towerSlotsAll env T(caps_etaFields caps));[|inversion hr;subst;exact hm].
    destruct(MajorPreparation.scopeAllowed d(mkAppN(EConst(caps_etaCtor caps)l)
      (MajorPreparation.etaFabArgs T(getAppArgs tm)major(caps_etaFields caps)))major);
      inversion hr;subst;[|exact hm].
    apply apps;[apply heta;reflexivity|apply eta_args;[apply args;exact ht|exact hm]].
  - destruct(Name_eqb n T&&(length(getAppArgs tm)=?np)&&(length(cv_lparams cvj)=?length l)&&
      MajorPreparation.andRescueSlots env(rr_ctor rl)np l);[|inversion hr;subst;exact hm].
    eapply fabrication;[exact hm| |exact hr];apply apps;[exact hc|apply Forall_app;split;[apply args;exact ht|]].
    repeat(constructor;[exact hm|]);constructor.
Qed.
Section Calls.
Variables(env:Env)(names:list Name)(r:CoreReduction.Calls).
Hypothesis calls:Calls env names r.
Hypothesis constructors:Constructors env names.
Lemma typed:forall mode d branch rl cvj np T cvT caps major v,
  Name_mem(rr_ctor rl)names=false->(branch=Eta->Name_mem(caps_etaCtor caps)names=false)->R names major->
  CachedMajorConversion.typed mode r env d branch rl cvj np T cvT caps major=ret v->R names v.
Proof.
  intros mode d branch rl cvj np T cvT caps major v hc heta hm hr;
    unfold CachedMajorConversion.typed in hr;apply bind_ok in hr as[tm[htm hr]].
  unfold CachedMajorTypes.typePure in htm;apply bind_ok in htm as[ty[ht htm]].
  eapply SourceNameFreeMajor.branch;[exact hc|exact heta|exact hm| |exact hr].
  eapply normal;[exact calls|eapply io;[exact calls|exact hm|exact ht]|exact htm].
Qed.
Theorem conversion:forall mode d recName rules major v,Heads env names rules->R names major->
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules major=ret v->R names v.
Proof.
  intros mode d recName rules major v heads hm hr;rewrite <-CachedMajorConversion.pure_reference in hr;unfold CachedMajorConversion.pure in hr.
  destruct(MajorPreparation.isCtorApp env major);[inversion hr;subst;exact hm|].
  destruct rules as[|rl[|rl' rest]];try solve[inversion hr;subst;exact hm].
  destruct(Env_find env(rr_ctor rl))as[ci|]eqn:hctor;[destruct ci|];try solve[inversion hr;subst;exact hm].
  destruct(getAppFn(IotaExecution.piResult(cv_type val)))eqn:hresult;try solve[inversion hr;subst;exact hm].
  destruct(Env_find env n)as[ci|]eqn:hind;[destruct ci|];try solve[inversion hr;subst;exact hm].
  pose proof(constructors _ _ _ _ hctor)as hc.
  destruct(rr_k rl);[eapply typed with(branch:=K);[exact hc|discriminate|exact hm|exact hr]|].
  destruct(rr_eta rl)eqn:heta.
  - eapply typed with(branch:=Eta);[exact hc| |exact hm|exact hr];intro;exact(heads rl(or_introl eq_refl)heta val numParams numFields n l val0 caps hctor hresult hind).
  - destruct(Name_eqb n MajorPreparation.andName);[eapply typed with(branch:=And);[exact hc|discriminate|exact hm|exact hr]|inversion hr;subst;exact hm].
Qed.
End Calls.
End SourceNameFreeMajor.
Print Assumptions SourceNameFreeMajor.conversion.
