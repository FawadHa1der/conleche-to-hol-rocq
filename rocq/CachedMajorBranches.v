(** Exact post-normalization K, structure eta and And rescue branches.
    Indexed projection guards are transported pointwise; fabricated terms
    acquire frames from the source scope/leaf guard itself. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation CoreReduction CoreKnot
  ResultRefinement MajorRefinement SourceFrame SourceScopeAllowed CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedFabrication CachedMajorGuards.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMajorBranches.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement IotaExecution.
Inductive Rescue:=K|Eta|And.
Definition afterI mode r fe d branch rl cvj cnP T cvT caps major tmaj:CheckCM Expr:=
  match getAppFn tmaj with
  |EConst T' ust=>match branch with
    |K=>if Name_eqb T' T&&(length(cv_lparams cvj)=?length ust)then
      if cnP<=?length(getAppArgs tmaj)then
        CachedFabrication.checkedFabricationI mode r d tmaj major
          (mkAppN(EConst(rr_ctor rl)ust)(firstn cnP(getAppArgs tmaj)))else retC major
      else retC major
    |Eta=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?caps_etaParams caps)&&
      (length ust=?length(cv_lparams cvT))&&capsNeverZero(cv_lparams cvT)ust caps&&
      negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
      CachedMajorGuards.towerSlotsAllF fe T(caps_etaFields caps)then
      let fab:=mkAppN(EConst(caps_etaCtor caps)ust)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))in
      retC(if MajorPreparation.scopeAllowed d fab major then fab else major)
      else retC major
    |And=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?cnP)&&
      (length(cv_lparams cvj)=?length ust)&&CachedMajorGuards.andRescueSlotsF fe(rr_ctor rl)cnP ust then
      CachedFabrication.checkedFabricationI mode r d tmaj major
        (mkAppN(EConst(rr_ctor rl)ust)(getAppArgs tmaj++[EProj T 0 major;EProj T 1 major]))
      else retC major end
  |_=>retC major end.
Definition after mode r env d branch rl cvj cnP T cvT caps major tmaj:Result Expr:=
  match getAppFn tmaj with
  |EConst T' ust=>match branch with
    |K=>if Name_eqb T' T&&(length(cv_lparams cvj)=?length ust)then
      if cnP<=?length(getAppArgs tmaj)then
        MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tmaj major
          (mkAppN(EConst(rr_ctor rl)ust)(firstn cnP(getAppArgs tmaj)))else ret major
      else ret major
    |Eta=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?caps_etaParams caps)&&
      (length ust=?length(cv_lparams cvT))&&capsNeverZero(cv_lparams cvT)ust caps&&
      negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
      MajorPreparation.towerSlotsAll env T(caps_etaFields caps)then
      let fab:=mkAppN(EConst(caps_etaCtor caps)ust)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))in
      if MajorPreparation.scopeAllowed d fab major then ret fab else ret major
      else ret major
    |And=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?cnP)&&
      (length(cv_lparams cvj)=?length ust)&&MajorPreparation.andRescueSlots env(rr_ctor rl)cnP ust then
      MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tmaj major
        (mkAppN(EConst(rr_ctor rl)ust)(getAppArgs tmaj++[EProj T 0 major;EProj T 1 major]))
      else ret major end
  |_=>ret major end.
Theorem refines:forall p q,CallsRefine p q ->forall mode env d branch rl cvj cnP T cvT caps major tmaj,
  Refines(after mode p env d branch rl cvj cnP T cvT caps major tmaj)
    (after mode q env d branch rl cvj cnP T cvT caps major tmaj).
Proof.
  intros;unfold after;destruct(getAppFn tmaj);try(apply reflexive).
  destruct branch;repeat match goal with
    | |- Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b
    end;try(apply reflexive);apply MajorRefinement.fabrication;apply MajorRefinement.major_calls;assumption.
Qed.
Theorem simulation:forall mode env fe r,
  (forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->CachedFramedCalls.Related mode env r ->
  forall s d branch rl cvj cnP T cvT caps major tmaj v out,CSOK mode env s ->Frame d major ->Frame d tmaj ->
  afterI mode r fe d branch rl cvj cnP T cvT caps major tmaj s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
    after mode(CoreKnot.pureKnot mode fuel)env d branch rl cvj cnP T cvT caps major tmaj=ret v.
Proof.
  intros mode env fe r hp calls s d branch rl cvj cnP T cvT caps major tmaj v out hs hm ht hr.
  unfold afterI in hr;unfold after.
  destruct(getAppFn tmaj);try(inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]).
  destruct branch.
  - destruct(Name_eqb n T&&(length(cv_lparams cvj)=?length l));
      [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
    destruct(cnP<=?length(getAppArgs tmaj));
      [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
    exact(CachedFabrication.simulation mode env r calls s d tmaj major _ v out hs ht hm hr).
  - rewrite(CachedMajorGuards.tower fe env hp)in hr.
    destruct(Name_eqb n T&&(length(getAppArgs tmaj)=?caps_etaParams caps)&&
      (length l=?length(cv_lparams cvT))&&capsNeverZero(cv_lparams cvT)l caps&&
      negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
      MajorPreparation.towerSlotsAll env T(caps_etaFields caps));
      [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
    destruct(MajorPreparation.scopeAllowed d
      (mkAppN(EConst(caps_etaCtor caps)l)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps)))major)eqn:hscope;
      inversion hr;subst;split;[exact hs|split|exact hs|split];try(exists 0;reflexivity);[|exact hm].
    exact(proj1(SourceScopeAllowed.frame _ _ _ hscope hm)).
  - rewrite(CachedMajorGuards.and_slots fe env hp)in hr.
    destruct(Name_eqb n T&&(length(getAppArgs tmaj)=?cnP)&&
      (length(cv_lparams cvj)=?length l)&&MajorPreparation.andRescueSlots env(rr_ctor rl)cnP l);
      [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
    exact(CachedFabrication.simulation mode env r calls s d tmaj major _ v out hs ht hm hr).
Qed.
End CachedMajorBranches.
Print Assumptions CachedMajorBranches.simulation.
