(** Actual cached major-to-constructor conversion, including raw K, eta and
    And rescues. The complete branch order is retained. Recursive inference
    and equality calls are backed at a common finite source fuel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame CachedState CachedInvariant
  CachedGuards CachedCoreCalls CachedFramedCalls CachedProofIrrelevance CachedMajorTypes CachedMajorBranches.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMajorConversion.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CachedMajorBranches IotaExecution.
Definition typedI mode r fe d branch rl cvj cnP T cvT caps major:CheckCM Expr:=
  bindC(CachedMajorTypes.typeI r d major)(afterI mode r fe d branch rl cvj cnP T cvT caps major).
Definition typed mode r env d branch rl cvj cnP T cvT caps major:Result Expr:=
  bind(CachedMajorTypes.typePure r env d major)(after mode r env d branch rl cvj cnP T cvT caps major).
Definition majorToCtorI mode r fe d(_recName:Name)rules major:CheckCM Expr:=
  if CachedGuards.isCtorAppC fe major then retC major else match rules with
  |[rl]=>match SourceIndex.find fe(rr_ctor rl)with
    |Some(CICtor cvj cnP _)=>match getAppFn(piResult(cv_type cvj))with
      |EConst T _=>match SourceIndex.find fe T with
        |Some(CIInd cvT caps)=>
          if rr_k rl then typedI mode r fe d K rl cvj cnP T cvT caps major
          else if rr_eta rl then typedI mode r fe d Eta rl cvj cnP T cvT caps major
          else if Name_eqb T MajorPreparation.andName then typedI mode r fe d And rl cvj cnP T cvT caps major
          else retC major|_=>retC major end
      |_=>retC major end|_=>retC major end|_=>retC major end.
Definition pure mode r env d(_recName:Name)rules major:Result Expr:=
  if MajorPreparation.isCtorApp env major then ret major else match rules with
  |[rl]=>match Env_find env(rr_ctor rl)with
    |Some(CICtor cvj cnP _)=>match getAppFn(piResult(cv_type cvj))with
      |EConst T _=>match Env_find env T with
        |Some(CIInd cvT caps)=>
          if rr_k rl then typed mode r env d K rl cvj cnP T cvT caps major
          else if rr_eta rl then typed mode r env d Eta rl cvj cnP T cvT caps major
          else if Name_eqb T MajorPreparation.andName then typed mode r env d And rl cvj cnP T cvT caps major
          else ret major|_=>ret major end
      |_=>ret major end|_=>ret major end|_=>ret major end.
Lemma pure_reference:forall mode r env d recName rules major,pure mode r env d recName rules major=
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules major.
Proof.
  intros;unfold pure,MajorPreparation.majorToCtor.
  destruct(MajorPreparation.isCtorApp env major);[reflexivity|].
  destruct rules as[|rl[|rl' rest]];try reflexivity.
  destruct(Env_find env(rr_ctor rl))as[ci|];try reflexivity;destruct ci;try reflexivity.
  destruct(getAppFn(piResult(cv_type val)));try reflexivity.
  destruct(Env_find env n)as[ci|];try reflexivity;destruct ci;try reflexivity.
  destruct(rr_k rl);[|destruct(rr_eta rl);[|destruct(Name_eqb n MajorPreparation.andName);[|reflexivity]]];
    unfold typed,CachedMajorTypes.typePure;rewrite CachedProofIrrelevance.bind_assoc;reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma typed_simulation:forall s d branch rl cvj cnP T cvT caps major v out,
  CSOK mode env s ->Frame d major ->typedI mode r fe d branch rl cvj cnP T cvT caps major s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
    typed mode(CoreKnot.pureKnot mode fuel)env d branch rl cvj cnP T cvT caps major=ret v.
Proof.
  intros s d branch rl cvj cnP T cvT caps major v out hs hm hr;unfold typedI,bindC in hr.
  apply bind_ok in hr as[[tm post][ht hr]];cbn[fst snd]in hr.
  destruct(CachedMajorTypes.simulation mode env r calls s d major tm post hs hm ht)as[hp[hft[ft hpt]]].
  destruct(CachedMajorBranches.simulation mode env fe r projections calls post d branch rl cvj cnP T cvT caps major tm v out hp hm hft hr)as[ho[hfv[fa hpa]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max ft fa)]];unfold typed.
  rewrite(CachedMajorTypes.monotone ft(Nat.max ft fa)(Nat.le_max_l ft fa)mode env d major tm hpt);cbn[bind ret].
  exact(CachedMajorBranches.refines _ _(CoreFuelMonotonicity.all_slots fa(Nat.max ft fa)(Nat.le_max_r ft fa)mode)
    mode env d branch rl cvj cnP T cvT caps major tm v hpa).
Qed.
Theorem simulation:forall s d recName rules major v out,CSOK mode env s ->Frame d major ->
  majorToCtorI mode r fe d recName rules major s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
    MajorPreparation.majorToCtor mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d recName rules major=ret v.
Proof.
  intros s d recName rules major v out hs hm hr;setoid_rewrite <-pure_reference.
  unfold majorToCtorI in hr;unfold pure;rewrite(proj1(CachedGuards.heads_correspond fe env lookup major))in hr.
  destruct(MajorPreparation.isCtorApp env major);[inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]|].
  destruct rules as[|rl[|rl' rest]];try(inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]).
  rewrite lookup in hr;destruct(Env_find env(rr_ctor rl))as[ci|];
    [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
  destruct ci;try(inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]).
  destruct(getAppFn(piResult(cv_type val)));try(inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]).
  rewrite lookup in hr;destruct(Env_find env n)as[ci|];
    [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]].
  destruct ci;try(inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]).
  destruct(rr_k rl);[|destruct(rr_eta rl);[|destruct(Name_eqb n MajorPreparation.andName);
    [|inversion hr;subst;split;[exact hs|split;[exact hm|exists 0;reflexivity]]]]].
  all: eapply typed_simulation;[exact hs|exact hm|exact hr].
Qed.
End Simulation.
End CachedMajorConversion.
Print Assumptions CachedMajorConversion.simulation.
