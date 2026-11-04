(** Actual K/eta/And rescue preserves raw name support. Eta constructor
    lookup is required only for an eta-marked selected installed rule. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreReduction
  CachedMajorTypes CachedMajorBranches CachedMajorConversion SourceResolveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolveMajor.
Import BlockInstallation SourceResolveSyntax CachedMajorBranches IotaExecution.
Definition Heads env rules:=forall rl,In rl rules->rr_eta rl=true->forall cvj np nf T us cvT caps,
  Env_find env(rr_ctor rl)=Some(CICtor cvj np nf)->
  getAppFn(IotaExecution.piResult(cv_type cvj))=EConst T us->
  Env_find env T=Some(CIInd cvT caps)->resolved env(caps_etaCtor caps)=true.
Definition Installed env:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->Heads env rules.
Lemma fabrication:forall mode r env d tm major fab v,R env major->R env fab->
  MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tm major fab=ret v->R env v.
Proof.
  intros mode r env d tm major fab v hm hf hr;unfold MajorPreparation.checkedFabrication in hr.
  destruct(MajorPreparation.scopeAllowed d fab major);[|inversion hr;subst;exact hm].
  apply bind_ok in hr as[tf[ht hr]];apply bind_ok in hr as[eq[he hr]];destruct eq;[|inversion hr;subst;exact hm].
  apply bind_ok in hr as[ok[ho hr]];destruct ok;inversion hr;subst;assumption.
Qed.
Lemma eta_args:forall env T xs major nf,resolved env T=true->Forall(R env)xs->R env major->
  Forall(R env)(MajorPreparation.etaFabArgs T xs major nf).
Proof.
  intros env T xs major nf hT hx hm;unfold MajorPreparation.etaFabArgs;apply Forall_app;split;[exact hx|].
  unfold MajorPreparation.etaProjs;apply Forall_forall;intros x hi;apply in_map_iff in hi as[j[<- hj]].
  change(resolved env T&&constsResolve env major=true);apply andb_true_iff;auto.
Qed.
Lemma branch:forall mode r env d branch rl cvj np T cvT caps major tm v,
  resolved env(rr_ctor rl)=true->resolved env T=true->
  (branch=Eta->resolved env(caps_etaCtor caps)=true)->R env major->R env tm->
  after mode r env d branch rl cvj np T cvT caps major tm=ret v->R env v.
Proof.
  intros mode r env d branch rl cvj np T cvT caps major tm v hc hT heta hm ht hr;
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
    apply apps;[apply heta;reflexivity|apply eta_args;[exact hT|apply args;exact ht|exact hm]].
  - destruct(Name_eqb n T&&(length(getAppArgs tm)=?np)&&(length(cv_lparams cvj)=?length l)&&
      MajorPreparation.andRescueSlots env(rr_ctor rl)np l);[|inversion hr;subst;exact hm].
    eapply fabrication;[exact hm| |exact hr];apply apps;[exact hc|apply Forall_app;split;[apply args;exact ht|]].
    repeat(constructor;[change(resolved env T&&constsResolve env major=true);apply andb_true_iff;auto|]);constructor.
Qed.
Section Calls.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis calls:Calls env r.
Lemma typed:forall mode d branch rl cvj np T cvT caps major v,
  resolved env(rr_ctor rl)=true->resolved env T=true->
  (branch=Eta->resolved env(caps_etaCtor caps)=true)->R env major->
  CachedMajorConversion.typed mode r env d branch rl cvj np T cvT caps major=ret v->R env v.
Proof.
  intros mode d branch rl cvj np T cvT caps major v hc hT heta hm hr;
    unfold CachedMajorConversion.typed in hr;apply bind_ok in hr as[tm[htm hr]].
  unfold CachedMajorTypes.typePure in htm;apply bind_ok in htm as[ty[ht htm]].
  eapply SourceResolveMajor.branch;[exact hc|exact hT|exact heta|exact hm| |exact hr].
  eapply normal;[exact calls|eapply io;[exact calls|exact hm|exact ht]|exact htm].
Qed.
Theorem conversion:forall mode d recName rules major v,Heads env rules->R env major->
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules major=ret v->R env v.
Proof.
  intros mode d recName rules major v heads hm hr;rewrite <-CachedMajorConversion.pure_reference in hr;unfold CachedMajorConversion.pure in hr.
  destruct(MajorPreparation.isCtorApp env major);[inversion hr;subst;exact hm|].
  destruct rules as[|rl[|rl' rest]];try solve[inversion hr;subst;exact hm].
  destruct(Env_find env(rr_ctor rl))as[ci|]eqn:hctor;[destruct ci|];try solve[inversion hr;subst;exact hm].
  destruct(getAppFn(IotaExecution.piResult(cv_type val)))eqn:hresult;try solve[inversion hr;subst;exact hm].
  destruct(Env_find env n)as[ci|]eqn:hind;[destruct ci|];try solve[inversion hr;subst;exact hm].
  assert(hc:resolved env(rr_ctor rl)=true)by(unfold resolved;rewrite hctor;reflexivity).
  assert(hT:resolved env n=true)by(unfold resolved;rewrite hind;reflexivity).
  destruct(rr_k rl);[eapply typed with(branch:=K);[exact hc|exact hT|discriminate|exact hm|exact hr]|].
  destruct(rr_eta rl)eqn:heta.
  - eapply typed with(branch:=Eta);[exact hc|exact hT| |exact hm|exact hr];intro;exact(heads rl(or_introl eq_refl)heta val numParams numFields n l val0 caps hctor hresult hind).
  - destruct(Name_eqb n MajorPreparation.andName);[eapply typed with(branch:=And);[exact hc|exact hT|discriminate|exact hm|exact hr]|inversion hr;subst;exact hm].
Qed.
End Calls.
End SourceResolveMajor.
Print Assumptions SourceResolveMajor.conversion.
